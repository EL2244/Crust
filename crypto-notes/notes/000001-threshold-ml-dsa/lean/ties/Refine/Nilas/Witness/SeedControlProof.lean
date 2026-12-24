import Refine.Nilas.Witness.SeedControlSteps
import Refine.Nilas.Witness.SeededProof
import Refine.Nilas.Proof.Signs.Real
/-! # The proof of the control on the streams -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function MeasureTheory ShortLived.Witness
open Refine.Nilas.Code
set_option maxRecDepth 10000
variable {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (u : (c : Cell) → c.Ans)

/-! ## Moves through the host -/
/-- Each value of `μ` meets `P`, and the event `f` has the law `q`. -/
def Told {β : Type} (P f : β → Prop) (q : PMF Prop) (μ : PMF β) : Prop := (∀ v ∈ μ.support, P v) ∧ μ.map f = q
theorem told_pure {β : Type} {P f : β → Prop} {x b} (h : P x) (e : f x ↔ b) : Told P f (PMF.pure b) (PMF.pure x) :=
  ⟨fun v hv => by cases (PMF.mem_support_pure_iff _ _).1 hv; exact h, (PMF.pure_map _ _).trans (congrArg _ (propext e))⟩
theorem told_bind {β γ : Type} {P f : β → Prop} {l : PMF γ} {q F} (h : ∀ c ∈ l.support, Told P f (q c) (F c)) :
    Told P f (l.bind q) (l.bind F) :=
  ⟨fun v hv => by obtain ⟨c, hc, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; exact (h c hc).1 v hv,
    by rw [PMF.map_bind]; exact Common.bind_congr_support _ fun c hc => (h c hc).2⟩
/-- The law of the program's end meets `Q`. -/
def Ends {α : Type} (p : Prog (Move Y) Move.Reply α) (s : State) (Q : PMF (α × State) → Prop) : Prop :=
  Q (Common.fixed g (p.serve (host true C.X (C.O g a) u) s))
variable {C g a u} {α : Type} {s : State} {Q : PMF (α × State) → Prop}
theorem ends_act (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α}
    (h : Q ((Common.fixed g (host true C.X (C.O g a) u x s)).bind fun v =>
      Common.fixed g ((k v.1).serve (host true C.X (C.O g a) u) v.2))) : Ends C g a u (act x >>= k) s Q := by
  change Q (Common.fixed g ((Prog.ask x k).serve _ s))
  simp only [Prog.serve, Code.fixed_bind]
  exact h
theorem ends_of (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} {r s'}
    (e : Common.fixed g (host true C.X (C.O g a) u x s) = PMF.pure (r, s')) (h : Ends C g a u (k r) s' Q) :
    Ends C g a u (act x >>= k) s Q := ends_act x (by rw [e, PMF.pure_bind]; exact h)
theorem ends_look (z : Nilas.Point Bytes Y.row.b) {k : z.Ans → Prog (Move Y) Move.Reply α} (h : Ends C g a u (k (g z)) s Q) :
    Ends C g a u (look z >>= k) s Q := ends_of (.code (.point z)) rfl h
theorem ends_seen (z : Nilas.Point Bytes Y.row.b) (hz : Encodable Y.set z) {k : z.Ans → Prog (Move Y) Move.Reply α}
    (h : Ends C g a u (k (seen C g a z)) s Q) : Ends C g a u (look z >>= k) s Q := ends_look z (C.tables g a z hz ▸ h)
theorem ends_stream (z : Spot) {k : Fresh → Prog (Move Y) Move.Reply α} (h : Ends C g a u (k (u (.inl z))) s Q) :
    Ends C g a u (act (.stream z) >>= k) s Q := ends_of (.stream z) rfl h
theorem ends_offer (ok : Y.Ok) (hS : Streams C) (p : ℕ) {x : Slice U8} {i : U8} (n : ℕ) (hn : i.val = n) {seed lasting id L named}
    {k : Said → Prog (Move Y) Move.Reply α} (hp : s.code.parties[p]? = some ⟨seed, lasting, some id⟩) (hc : p ∉ s.code.corrupt)
    (hl : Listed Y (bytes x.val) n (bytes id.public.val)) (hL : (listOf (bytes x.val)).1 = L)
    (new : (p, rest named (seen C g a (.list L)) (Nilas.le 1 n)) ∉ s.offered)
    (h : let D : Fresh := u (.inl (false, put 64 lasting (rest named (seen C g a (.list L)) (Nilas.le 1 n))))
      ∀ v r, At C g a p id L r (run (seen C g a) p n L (Y.shareFrom D).1 (Y.shareFrom D).2 none none (fun _ => none) 0 0) 0 →
      Ends C g a u (k v) ⟨{ s.code with runs := update s.code.runs s.code.next (some r), next := s.code.next + 1 },
        (p, rest named (seen C g a (.list L)) (Nilas.le 1 n)) :: s.offered⟩ Q) :
    Ends C g a u (act (.offer p x i named) >>= k) s Q := by
  subst hn
  obtain ⟨v, r, e, hr⟩ := offer_known (g := g) (a := a) ok hS p hl hL (fun z => u (.inl z)) named lasting
  refine ends_of _ ?_ (h v r hr)
  subst hL
  simp only [host, hp]
  rw [if_pos ⟨hc, hl, fun _ => new⟩]
  simp only [if_true]
  refine congrArg PMF.pure ?_
  split <;> rename_i c <;> cases e.symm.trans c
  rfl
variable {ℓ : ℕ} {r : Run} (hr : s.code.runs ℓ = some r) (hc : r.p ∉ s.code.corrupt) {k : Said → Prog (Move Y) Move.Reply α}
include hr hc
theorem ends_open {τ v r'} {request : Slice U8} (hs : Code.Short request) (e : @«open» (C.X (C.O g a)) request τ r = some (v, r'))
    (h : Ends C g a u (k v) ⟨{ s.code with runs := update s.code.runs ℓ (some r') }, s.offered⟩ Q) :
    Ends C g a u (act (.code (.open ℓ request τ)) >>= k) s Q := by
  refine ends_of _ ?_ h
  simp only [host, Code.host, if_pos hs, onRun, hr, if_neg hc, e]
  rfl
theorem ends_finish {request} {σ : Coins → Option Bytes} {P f} {q : Coins → PMF Prop}
    (e : ∀ rnd, ∃ r', @finish (C.X (C.O g a)) request rnd r = some (some ((σ rnd).elim (.Err .Identity) .Ok), r'))
    (yes : ∀ rnd v r', σ rnd = some v → Ends C g a u (k (some (.Ok v)))
      ⟨{ s.code with runs := update s.code.runs ℓ (some r'), coins := (r.p, rnd) :: s.code.coins }, s.offered⟩ (Told P f (q rnd)))
    (no : ∀ rnd r', σ rnd = none → Ends C g a u (k (some (.Err .Identity)))
      ⟨{ s.code with runs := update s.code.runs ℓ (some r') }, s.offered⟩ (Told P f (q rnd))) :
    Ends C g a u (act (.code (.finish ℓ request)) >>= k) s (Told P f ((unif Coins).bind q)) := ends_act _ <| by
  change Told P f _ (((unif Coins).bind fun rnd => PMF.pure _).bind _)
  rw [PMF.bind_bind]
  refine told_bind fun rnd _ => ?_
  rw [PMF.pure_bind]
  obtain ⟨r', e⟩ := e rnd
  simp only [onRun, hr, if_neg hc, e]
  rcases c : σ rnd with _ | v
  exacts [no rnd r' c, yes rnd v r' c]
omit hr hc

/-! ## The verifier takes the forgery -/
theorem forged_len : (forged g a).ct.length = 48 := by
  show (take 48 _).length = 48
  rw [take, List.length_take, List.length_ofFn]; rfl
theorem forged_sig : (Fips204.encodeSig (forged g a)).length = 3309 ∧
    (Fips204.sigDecode Fips204.ml65 (Fips204.encodeSig (forged g a))).2.2.isSome ∧ sigOf (Fips204.encodeSig (forged g a)) = forged g a := by
  have h := sig_zero (forged_len (g := g) (a := a))
  rwa [show (⟨(forged g a).ct, 0, fun _ => false⟩ : Sig) = forged g a from rfl] at h
/-- The forgery with the vouches `v₁` and `v₂`. -/
abbrev claim₂ (Y : Setting) (a : Rho × Mat) (z z' v₁ v₂ : Bytes) (σ : Sig) : Output :=
  ⟨slice (encodeList Y.set ⟨2, 2, 0, [z, z']⟩), slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++
    (terms Witness.plainTerms).bytes ++ [v₁, v₂].flatten), 0#u64, slice [], slice [], [slice (Fips204.encodeSig σ)]⟩
theorem forged_wins (hT : Y.T = 2) (hs : Y.set = 65 ∨ Y.set = 87) {x x' : Party} (hz : x.key.length = if Y.set = 65 then 1952 else 2592)
    (hz' : x'.key.length = if Y.set = 65 then 1952 else 2592) (ne : x.key ≠ x'.key)
    (ht : Takes C g a) {v₁ v₂ : Bytes} (hv : ∀ e ∈ [(x.key, v₁), (x'.key, v₂)], e.2.length = sigLen Y.set ∧ (C.O g a).verify Y.set e.1
      (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨seen C g a (.list ⟨2, 2, 0, [x.key, x'.key]⟩), [1, 2], PK.of a 0,
        ⟨0, 0, []⟩⟩)) e.2 = true) {t : Code.State} (h1 : t.parties = [x, x']) (h2 : t.corrupt = []) (h3 : t.log = []) :
    (∃ v, @verdict (C.X (C.O g a)) (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) = some (some v)) ∧
      @wins Y (C.X (C.O g a)) (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) t := by
  let _ : nilas.Ext := C.X (C.O g a)
  have hX := (C.runs g a).1
  have big := Witness.max_ge
  obtain ⟨⟨wf, nd⟩, eL⟩ := two_keys hs hz hz' ne
  rw [eL] at nd
  have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
  have l₁ : v₁.length = _ := (hv _ (.head _)).1
  have l₂ : v₂.length = _ := (hv _ (.tail _ (.head _))).1
  have len : (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++ (terms Witness.plainTerms).bytes ++
      [v₁, v₂].flatten).length ≤ 2 ^ 30 := by
    simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, Witness.plain_bytes, List.length_replicate,
      List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, l₁, l₂]; omega
  obtain ⟨rv, ev, hl⟩ := spec_imp_exists (holds_of_decode hX (slice (encodeList Y.set ⟨2, 2, 0, [x.key, x'.key]⟩)))
  rcases rv with v | _
  swap; · exact absurd wf hl
  have hl := hl.2
  rw [eL] at hl
  have eh : bytes v.hash.val = List.ofFn (seen C g a (.list ⟨2, 2, 0, [x.key, x'.key]⟩)) := by
    rw [← ofFn_fixed64, hl.2.2.2.2.2.2.2.2]
    exact ((ofFn_fix_le 64 _ (by simp [first])).trans (List.take_of_length_le (by simp [first]))).symm
  obtain ⟨k, ek, k2, k3, k4⟩ := Signs.check_takes hX hl nd (S := [1, 2]) (vs := [v₁, v₂]) (Code.bytes_slice len) rfl ⟨by simp, by simp⟩
    (by rw [Witness.terms_plain]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩) (encode_len _) rfl
    (fun σ h => by rcases List.mem_pair.1 h with rfl | rfl <;> assumption)
    fun j p σ c1 c2 => by
      rw [eh, Witness.terms_plain]
      rcases j with _ | _ | j <;> simp at c1 c2 <;> subst c1 c2
      exacts [⟨x.key, rfl, (hv _ (.head _)).2⟩, ⟨x'.key, rfl, (hv _ (.tail _ (.head _))).2⟩]
  have s1 := (forged_sig (g := g) (a := a)).1
  rw [Witness.terms_plain] at k4
  rw [show [1, 2].length = 2 from rfl] at ek
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice []) (slice (Fips204.encodeSig (forged g a))) hX)
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k4).le, Nat.zero_le _⟩, by rw [← bytes_length, slice_nil]; simp, by
    rw [k3, slice_nil, Code.bytes_slice (s1.le.trans (by decide))]; exact ht⟩
  obtain ⟨st, est, -⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a1 := congrArg List.length k2
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k4
    simp only [nats_length, bytes_length, encode_len, terms, List.length_cons, List.length_nil] at a1 a2 a3
    simp only [deref_val]; omega))
  have e : verdict (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) = some (some ([1, 2], bytes st.val)) := by
    simp only [verdict, value_ok ev, value_ok ek, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb,
      value_ok est, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, k2]
  refine ⟨⟨_, e⟩, .inr ⟨short_slice len, ?_⟩⟩
  rw [e]
  simp only [eL]
  exact ⟨trivial, hT.symm, by simp, .inr (.inr ⟨1, by simp, 0, x, by rw [h1]; rfl, by rw [h2]; nofun, rfl, by rw [h3]; simp⟩)⟩

/-! ## The run -/
theorem set_of (h : Y.ids ≠ .MlDsa44) : Y.set = 65 ∨ Y.set = 87 := by
  unfold Setting.set; cases e : Y.ids
  exacts [absurd e h, .inl rfl, .inr rfl]
theorem id_set {c id} (e : @enrol (C.X (C.O g a)) Y.ids c = some ⟨c.1, c.2, some id⟩) : id.set = Y.ids ∧
    (C.O g a).keygen Y.set c.1 = some (bytes id.public.val, bytes id.secret.val) := by
  obtain ⟨r, er, h1, h2⟩ := spec_imp_exists (from_seed_spec (C.runs g a).1 Y.ids (arr 32#usize c.1))
  unfold enrol at e
  rw [value_ok er, Option.map_some] at e
  obtain rfl : r = some id := congrArg Party.id (Option.some.inj e)
  exact ⟨h2 id rfl, by rw [← show Rust.fixed 32 (arr 32#usize c.1).val = c.1 from fixed_arr 32#usize _, ← h1]; rfl⟩
theorem enrol_lasting {X set s id} (l : Dig) (e : @enrol X set (s, 0) = some ⟨s, 0, id⟩) : @enrol X set (s, l) = some ⟨s, l, id⟩ := by
  obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
  obtain rfl : r = id := congrArg Party.id e
  exact congrArg (Option.map _) er
theorem vouching_seen {i₀ i₁} (v₀ : Serves Y (C.O g a) i₀) (v₁ : Serves Y (C.O g a) i₁) : vouching C g a i₀ i₁ =
    (unif Coins).bind fun c₀ => (unif Coins).bind fun c₁ => PMF.pure (
      ((C.O g a).sign Y.set (bytes i₀.secret.val) (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨seen C g a
        (.list ⟨2, 2, 0, [bytes i₀.public.val, bytes i₁.public.val]⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)) c₀).isSome ∧
      ((C.O g a).sign Y.set (bytes i₁.secret.val) (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨seen C g a
        (.list ⟨2, 2, 0, [bytes i₀.public.val, bytes i₁.public.val]⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)) c₁).isSome) := by
  rewrite [show seen C g a (.list ⟨2, 2, 0, [bytes i₀.public.val, bytes i₁.public.val]⟩) = g _ from
    C.tables g a _ ⟨by simp [Nilas.Committee.Ok], by simp [v₀.1, v₁.1]⟩]
  rfl

theorem thief_run (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) (hS : Streams C) {s₀ s₁ i₀ i₁} :
    let x₀ : Party := ⟨s₀, u (.inr 0), some i₀⟩; let x₁ : Party := ⟨s₁, u (.inr 1), some i₁⟩
    Paired C g a s₀ s₁ i₀ i₁ →
    Ends C g a u (thief Y (u (.inr 0)) (u (.inr 1)) (a, [x₀.key, x₁.key])) ⟨⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []⟩ (Told
      (fun r => r.2.code.broke = false ∧ r.2.code.corrupt = [] ∧ r.2.code.log = [] ∧ r.2.code.parties = [x₀, x₁] ∧
        (r.2.code.coins.length = 2 → (∃ v, @verdict (C.X (C.O g a)) r.1 = some (some v)) ∧ @wins Y (C.X (C.O g a)) r.1 r.2.code))
      (·.2.code.coins.length = 2) (vouching C g a i₀ i₁)) := by
  intro x₀ x₁ ⟨e₀, e₁, v₀, v₁, ne, ht⟩
  have hs := set_of hi
  have d₀ := (id_set (c := (s₀, 0)) e₀).1
  have d₁ := (id_set (c := (s₁, 0)) e₁).1
  rewrite [vouching_seen v₀ v₁]
  obtain ⟨wf, eL⟩ := two_keys hs v₀.1 v₁.1 ne
  have win := @forged_wins Y C g a hT hs x₀ x₁ v₀.1 v₁.1 ne ht
  have sound {id : certificate.Identity} (hid : id.set = Y.ids) (hv : Serves Y (C.O g a) id) {m rnd σ}
      (c : (C.O g a).sign Y.set (bytes id.secret.val) m rnd = some σ) :
      σ.length = sigLen Y.set ∧ (C.O g a).verify Y.set (bytes id.public.val) m σ = true := by
    have := hv.2 m rnd σ (by rw [hid]; exact c)
    rwa [hid] at this
  unfold thief
  dsimp only
  rw [show [x₀.key, x₁.key].getD 0 [] = x₀.key from rfl, show [x₀.key, x₁.key].getD 1 [] = x₁.key from rfl]
  change ∀ {v₁ v₂ : Bytes}, _ at win
  generalize hz : x₀.key = z at win ⊢
  generalize hz' : x₁.key = z' at win ⊢
  have hz : bytes i₀.public.val = z := hz
  have hz' : bytes i₁.public.val = z' := hz'
  rw [hz, hz'] at wf eL ⊢
  have lz : z.length = if Y.set = 65 then 1952 else 2592 := hz ▸ v₀.1
  have lz' : z'.length = if Y.set = 65 then 1952 else 2592 := hz' ▸ v₁.1
  generalize hL : (⟨2, 2, 0, [z, z']⟩ : Nilas.Committee Bytes) = L at wf eL ⊢
  have hn : L.n = 2 := hL ▸ rfl
  have k₀ : L.key 1 = some (bytes i₀.public.val) := by rw [← hL, hz]; rfl
  have k₁ : L.key 2 = some (bytes i₁.public.val) := by rw [← hL, hz']; rfl
  have listed {i key} (c : L.key i = some key) : Listed Y (bytes (slice (encodeList Y.set L)).val) i key :=
    ⟨wf, by rw [eL], by rw [eL, ← hL]; exact hT.symm, by rw [eL]; exact c⟩
  have no : ∀ {p : ℕ}, p ∉ ([] : List ℕ) := List.not_mem_nil
  refine ends_seen _ (by rw [← hL]; exact ⟨by simp [Nilas.Committee.Ok], by simp [lz, lz']⟩) ?_
  refine ends_offer ok hS 0 1 rfl rfl no (listed k₀) (congrArg Prod.fst eL) List.not_mem_nil fun _ r₁ a₁ => ?_
  refine ends_offer ok hS 1 2 rfl rfl no (listed k₁) (congrArg Prod.fst eL) (fun c =>
    absurd (Prod.mk.inj (List.mem_singleton.1 c)).1 (by decide)) fun _ r₂ a₂ => ?_
  refine ends_stream _ (ends_stream _ ?_)
  clear e₀ e₁
  revert d₀ d₁
  generalize Y.shareFrom _ = d₁ at a₁ ⊢
  generalize Y.shareFrom _ = d₂ at a₂ ⊢
  intro h₀ h₁
  refine ends_seen _ (by exact (by decide : 1 < 256)) (ends_seen _ (by exact (by decide : 2 < 256)) ?_)
  refine ends_seen _ (by rw [Witness.terms_plain]; exact ⟨by decide, rfl, by decide, by decide, by decide, by decide⟩)
    (ends_seen _ (by exact trivial) ?_)
  obtain ⟨sh, t1, t2⟩ := opening_facts [(seen C g a (.share (seen C g a (.list L)) 1 d₁.2)).1,
    (seen C g a (.share (seen C g a (.list L)) 2 d₂.2)).1] rfl (Nilas.turned (seen C g a (.turn (seen C g a
      (.key (seen C g a (.list L)) [1, 2] [(seen C g a (.share (seen C g a (.list L)) 1 d₁.2)).1,
        (seen C g a (.share (seen C g a (.list L)) 2 d₂.2)).1] 0 ⟨0, 0, []⟩))))
      [(seen C g a (.share (seen C g a (.list L)) 1 d₁.2)).2, (seen C g a (.share (seen C g a (.list L)) 2 d₂.2)).2])
  rw [Witness.terms_plain]
  obtain ⟨_, w₁, e₁, b₁⟩ := open_known a₁ sh t1 ((congrArg (openOf · _) hT).trans t2)
    (by rw [Witness.terms_plain]; exact open_passes hT (.inl ⟨rfl, rfl⟩) hn)
  obtain ⟨_, w₂, e₂, b₂⟩ := open_known a₂ sh t1 ((congrArg (openOf · _) hT).trans t2)
    (by rw [Witness.terms_plain]; exact open_passes hT (.inr ⟨rfl, rfl⟩) hn)
  refine ends_open (r := r₁) rfl no sh e₁ (ends_open (r := r₂) rfl no sh e₂ ?_)
  have ops := (congrArg (openingsOf · _) hT).trans (two_openings d₁.2 d₂.2)
  obtain ⟨_, f₁⟩ := finish_zero (a := a) (f := seen C g a) hT (p := 0) (i := 1) (L := L) (s := d₁.1) (u := d₁.2) (u₁ := d₁.2) (u₂ := d₂.2)
  obtain ⟨_, f₂⟩ := finish_zero (a := a) (f := seen C g a) hT (p := 1) (i := 2) (L := L) (s := d₂.1) (u := d₂.2) (u₁ := d₁.2) (u₂ := d₂.2)
  have g₁ := finish_known b₁ h₀ k₀ rfl ops f₁
  have g₂ := finish_known b₂ h₁ k₁ rfl ops f₂
  subst hL
  simp only [claim₂, Witness.terms_plain] at win
  refine ends_finish (r := w₁) rfl no g₁ (fun c₁ w₁' _ y₁ => ?_) fun c₁ _ y₁ => ?_
  all_goals refine ends_finish (r := w₂) rfl no g₂ (fun c₂ w₂' _ y₂ => ?_) fun c₂ _ y₂ => ?_
  all_goals refine ends_look (.h _) (ends_look (.h _) (ends_look (.h _) (told_pure ⟨rfl, rfl, rfl, rfl, fun two => ?_⟩ ?_)))
  · exact win (fun v c => by
      rcases List.mem_pair.1 c with rfl | rfl
      · have := sound h₀ v₀ y₁; rwa [hz] at this
      · have := sound h₁ v₁ y₂; rwa [hz'] at this) rfl rfl rfl
  · exact iff_of_true rfl (by rewrite [y₁, y₂]; exact ⟨rfl, rfl⟩)
  · cases two
  · exact iff_of_false nofun (by rewrite [y₂]; exact fun c => nomatch c.2)
  · cases two
  · exact iff_of_false nofun (by rewrite [y₁]; exact fun c => nomatch c.1)
  · cases two
  · exact iff_of_false nofun (by rewrite [y₁]; exact fun c => nomatch c.1)

theorem chance_bind {β : Type} (p : PMF β) (k : β → PMF Prop) : (p.bind k) True = mean p fun x => k x True := by
  rw [PMF.bind_apply]; rfl
theorem chance_map {β : Type} (p : PMF β) (f : β → Prop) : (p.map f) True = mean p fun x => ind (f x) := by
  refine (chance_bind p _).trans (mean_congr _ fun x _ => ?_)
  simp [ind, PMF.pure_apply]
theorem ready_eq : ready C g = mean (unif (Rho × Mat)) fun a => mean (unif Coins) fun s₀ => mean (unif Coins) fun s₁ =>
    mean (unif Coins) fun c₀ => mean (unif Coins) fun c₁ => ind (∃ i₀ i₁, Paired C g a s₀ s₁ i₀ i₁ ∧ Given C g a i₀ i₁ c₀ c₁) := by
  simp only [ready, chance_bind, chance_map]
theorem ready_le (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) (hS : Streams C) : ready C g ≤ shownAt C (thief Y) g u := by
  have split {α : Type} (p : Nilas.Code Bytes Y.row.b α) (k : α → Nilas.Code Bytes Y.row.b Prop) :
      Common.fixed g (p >>= k) True = mean (Common.fixed g p) fun x => Common.fixed g (k x) True := by
    rw [ShortLived.Witness.fixed_bind, chance_bind]
  rw [ready_eq]
  refine le_of_le_of_eq ?_ (split _ _).symm
  rw [show Common.fixed g (sample (unif (Rho × Mat)) : Nilas.Code Bytes Y.row.b _) = unif (Rho × Mat) from PMF.bind_pure _]
  refine mean_mono _ fun a _ => le_of_le_of_eq ?_ (split _ _).symm
  rw [show Common.fixed g (each 2 fun _ => (sample (unif Coins) : Nilas.Code Bytes Y.row.b Coins)) =
    (unif Coins).bind fun s₀ => (unif Coins).bind fun s₁ => PMF.pure (Fin.cons s₀ (Fin.cons s₁ Fin.elim0)) from rfl, mean_bind]
  refine mean_mono _ fun s₀ _ => ?_
  rw [mean_bind]
  refine mean_mono _ fun s₁ _ => ?_
  rw [mean_pure]
  by_cases c : ∃ i₀ i₁, Paired C g a s₀ s₁ i₀ i₁
  swap
  · refine le_of_eq_of_le ((mean_congr _ fun c₀ _ => (mean_congr _ fun c₁ _ => if_neg fun ⟨i₀, i₁, h, _⟩ => c ⟨i₀, i₁, h⟩).trans
      (mean_const _ 0)).trans (mean_const _ 0)) zero_le
  obtain ⟨i₀, i₁, h⟩ := c
  obtain ⟨paths, law⟩ := thief_run (u := u) hT ok hi hS h
  have e : [(s₀, u (.inr 0)), (s₁, u (.inr 1))].mapM (@enrol (C.X (C.O g a)) Y.ids) =
      some [⟨s₀, u (.inr 0), some i₀⟩, ⟨s₁, u (.inr 1), some i₁⟩] := by
    rw [List.mapM_cons, List.mapM_cons, enrol_lasting _ h.1, enrol_lasting _ h.2.1]; rfl
  generalize ec : List.mapM (m := Option) _ _ = o
  obtain rfl := ec.symm.trans e
  refine le_of_le_of_eq ?_ (split _ _).symm
  refine le_trans (b := vouching C g a i₀ i₁ True) ?_ ?_
  · simp only [vouching, chance_bind, chance_map]
    refine mean_mono _ fun c₀ _ => mean_mono _ fun c₁ _ => ?_
    by_cases c : ∃ j₀ j₁, Paired C g a s₀ s₁ j₀ j₁ ∧ Given C g a j₀ j₁ c₀ c₁
    swap; · exact (if_neg c).trans_le zero_le
    obtain ⟨j₀, j₁, h', w⟩ := id c
    obtain rfl := Option.some.inj (congrArg Party.id (Option.some.inj (h.1.symm.trans h'.1)))
    obtain rfl := Option.some.inj (congrArg Party.id (Option.some.inj (h.2.1.symm.trans h'.2.1)))
    exact ((if_pos c).trans (if_pos w).symm).le
  · rewrite [← law, chance_map]
    refine mean_mono _ fun r hr => ?_
    by_cases two : r.2.code.coins.length = 2
    swap; · exact (if_neg two).trans_le zero_le
    rewrite [eq_true ((paths r hr).2.2.2.2 two).2]
    exact ((if_pos two).trans (PMF.pure_apply_self _).symm).le

theorem hiddenIsNeeded : HiddenIsNeeded := fun Y C hT ok hi hS => by
  refine ⟨fun l₀ l₁ => ⟨fun i => ⟨?_, ?_, ?_⟩, fun i => ?_⟩, fun g u a s₀ s₁ i₀ i₁ => thief_run hT ok hi hS,
    fun g u => ready_le hT ok hi hS, ?_⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  · repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  let _ : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  let _ : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  refine lintegral_mono fun g => le_trans ?_ (lintegral_mono fun u => ready_le hT ok hi hS)
  rw [lintegral_const, measure_univ, mul_one]

section
open Fips204
variable {G Λ} (S : Code.Stock Y G Λ) (g a)
theorem stock_serves (hi : Y.ids ≠ .MlDsa44) (c id) (e : @enrol (S.X (S.O g a)) Y.ids c = some ⟨c.1, c.2, some id⟩) :
    Serves Y (S.O g a) id := by
  have st := S.standard g a
  obtain ⟨hs, hk⟩ := id_set (C := S.toOutside) e
  obtain ⟨c1, c2⟩ := Fips204.Main.correct _ (stock_par Y.ids) (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used
    (bytes id.public.val) (bytes id.secret.val)
  obtain ⟨made, full⟩ := Option.filter_eq_some_iff.1 ((st.keygen ..).symm.trans hk)
  obtain ⟨l1, l2, paired⟩ := c1 _ made
  refine ⟨l1.trans ?_, fun m rnd σ hσ => ?_⟩
  · unfold Setting.set; revert hi; cases Y.ids
    exacts [fun h => absurd rfl h, fun _ => rfl, fun _ => rfl]
  rw [Option.mem_def, hs, st.sign, if_pos l2] at hσ
  have v := (c2 l2 paired m _ [] [] σ).2.1 hσ
  rw [hs]
  refine ⟨(Signs.sig_length v).trans ?_, (st.verify ..).2 ⟨of_decide_eq_true full, v⟩⟩
  revert hi; cases Y.ids
  exacts [fun h => absurd rfl h, fun _ => rfl, fun _ => rfl]
theorem stock_takes (ball : (sampleInBall ml65 (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used (forged g a).ct).isSome) :
    Takes S.toOutside g a := by
  obtain ⟨A, hA, eA⟩ := (S.setAt a).1
  have l := encode_len (PK.of a 0)
  obtain ⟨e1, e2⟩ := PK.encode_inj (encode_toPK l A)
  have key : toPK (PK.of a 0).encode A = PK.of a 0 := by
    have : (toPK (PK.of a 0).encode A).A = a.2 := eA
    rcases ek : toPK (PK.of a 0).encode A with ⟨_, _, _⟩
    rw [ek] at e1 e2 this
    obtain rfl := e1; obtain rfl := e2; obtain rfl := this; rfl
  have lc := forged_len (g := g) (a := a)
  have acc : Common.fixed g (accepts Nilas.hashH 55 (PK.of a 0) (Nilas.formatted [] []) (forged g a)) = PMF.pure True :=
    accepts_zero (g := g) (hash := Nilas.hashH) (fun _ => rfl) a _
  obtain ⟨s1, s2, s3⟩ := forged_sig (g := g) (a := a)
  unfold Takes
  generalize forged g a = σ at *
  generalize encodeSig σ = w at *
  rw [accepts_hashed g _ (fun x hx => out_long _ (S.G' a) hx) _ _ _ _ (lc.le.trans (by decide))] at acc
  rcases d : sigDecode ml65 w with ⟨ct, z, _ | h⟩ <;> rw [d] at s2
  · cases s2
  rw [sigOf, d] at s3
  subst s3
  refine ((S.standard g a).stock ..).2 ((Fips204.agrees _ _ _ _ _ A (by decide) l ?_ ?_).2 ⟨s1, _, _, h, d, ?_⟩)
  · rw [← rho_toPK l A, key, ← expandA_congr (X := ⟨fun _ _ => 0, S.G' a⟩) (X' := xofOf (Λ.long fun x => g (.h x)) (S.G' a)) rfl]
    exact hA
  · rw [d]; exact ball
  · rw [key]; exact acc
end
theorem lax_ready (row) (g) : 1 ≤ ready (apartCalls row).toOutside g + 1 / 2 ^ 256 := by
  have tail (s₀ : Coins) : mean (unif Coins) (fun s₁ => ind (s₁ ∈ ({s₀} : Set Coins))) ≤ 1 / 2 ^ 256 :=
    (mean_unif_set {s₀} 1 (by simp)).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num)
  have lift {α : Type} (p : PMF α) {f : α → ENNReal} {e : ENNReal} (h : ∀ x, 1 ≤ f x + e) : 1 ≤ mean p f + e := by
    rw [← mean_const p e, ← mean_add, ← mean_const p 1]; exact mean_mono _ fun x _ => h x
  rw [ready_eq]
  refine lift _ fun a => lift _ fun s₀ => le_trans ?_ (add_le_add le_rfl (tail s₀))
  rw [← mean_add, ← mean_const (unif Coins) 1]
  refine mean_mono _ fun s₁ _ => ?_
  by_cases c : s₁ = s₀
  · rw [show ind (s₁ ∈ ({s₀} : Set Coins)) = 1 from if_pos c]
    exact le_add_self
  refine lift _ fun c₀ => lift _ fun c₁ => le_add_right (Eq.ge (if_pos ?_))
  have made (s : Coins) : ∃ i : certificate.Identity, value (@certificate.Identity.from_seed ((apartCalls row).X ((apartCalls row).O g a))
      .MlDsa87 (arr 32#usize s)) = some (some i) ∧ bytes i.public.val = seedKey s ∧ i.set = .MlDsa87 := by
    obtain ⟨r, er, hr, hs⟩ := spec_imp_exists (from_seed_spec ((apartCalls row).runs g a).1 .MlDsa87 (arr 32#usize s))
    obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 hr
    refine ⟨i, value_ok er, (congrArg Prod.fst hi).trans (congrArg seedKey (fixed_arr 32#usize _)), hs i rfl⟩
  choose id e k hs using made
  have signs (s sk m rnd) : ((apartCalls row).O g a).sign s sk m rnd = some (.replicate 4627 0) := rfl
  have serves (s) : Serves ⟨2, row, laxApart, .MlDsa87⟩ ((apartCalls row).O g a) (id s) := by
    refine ⟨by rw [k, seedKey_length]; rfl, fun m rnd σ hσ => ?_⟩
    rw [Option.mem_def, signs] at hσ
    rw [hs, ← Option.some.inj hσ, List.length_replicate]
    exact ⟨rfl, (lax_verify 2 row g a 87 (bytes (id s).public.val) m (.replicate 4627 0)).2 fun c => absurd c (by decide)⟩
  refine ⟨id s₀, id s₁, ⟨congrArg (Option.map _) (e s₀), congrArg (Option.map _) (e s₁), serves _, serves _, fun h => c ?_, ?_⟩,
    by rw [signs]; rfl, by rw [signs]; rfl⟩
  · exact List.ofFn_injective (List.append_cancel_right (List.append_cancel_left ((k s₁).symm.trans (h.symm.trans (k s₀)))))
  · obtain ⟨s1, s2, s3⟩ := forged_sig (Y := ⟨2, row, laxApart, .MlDsa87⟩) (g := g) (a := a)
    refine (lax_verify 2 row g a ..).2 fun _ => ⟨s1, s2, ?_⟩
    rw [keyOf_zero, s3]
    exact accepts_zero (g := g) (hash := Nilas.hashH) (fun _ => rfl) a _
theorem controlLives : ControlLives := by
  refine ⟨fun _ _ _ S g a hi => ⟨stock_serves g a S hi, stock_takes g a S⟩, fun row ok => ⟨apartCalls row, lax_streams row, ?_⟩⟩
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have all : 1 ≤ readyOnTables (apartCalls row).toOutside + 1 / 2 ^ 256 := by
    have := lintegral_mono (μ := Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure) (lax_ready row)
    rwa [lintegral_const, measure_univ, mul_one, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at this
  exact ⟨all, all.trans (add_le_add (hiddenIsNeeded _ _ rfl ok nofun (lax_streams row)).2.2.2 le_rfl)⟩
end Refine.Nilas.Seeded
