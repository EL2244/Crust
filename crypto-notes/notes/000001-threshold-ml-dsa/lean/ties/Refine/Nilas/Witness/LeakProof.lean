import Refine.Nilas.Witness.Leak
import Refine.Nilas.Witness.SeedControlProof
import Refine.Nilas.Proof.Leak.Win
/-! # The proofs of the witnesses for the game with leaks -/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function MeasureTheory ShortLived.Witness
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms
open Refine.Nilas.Seeded (Serves Takes At seen two_keys open_known finish_known finish_zero forged_wins claim₂ set_of id_set forged
  Paired vouching vouching_seen Told told_pure told_bind)
set_option maxRecDepth 10000
variable {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat)

/-! ## Moves through the host -/
/-- The law of the program's end meets `Φ`. -/
def Obeys {α : Type} (p : Prog (Move Y) Reply α) (s : State) (Φ : PMF (α × State) → Prop) : Prop :=
  Φ (Common.fixed g (p.serve (host C.X (C.O g a)) s))
def All {α : Type} (Q : α → State → Prop) (μ : PMF (α × State)) : Prop := ∀ v ∈ μ.support, Q v.1 v.2
abbrev Ends {α : Type} (p : Prog (Move Y) Reply α) (s : State) (Q : α → State → Prop) : Prop := Obeys C g a p s (All Q)
/-- A mixture of laws that meet `Φ` meets it. -/
def Mixes {β : Type} (Φ : PMF β → Prop) : Prop :=
  ∀ {γ : Type} (l : PMF γ) (F : γ → PMF β), (∀ c ∈ l.support, Φ (F c)) → Φ (l.bind F)
variable {C g a} {α : Type} {s : State} {Q : α → State → Prop} {Φ : PMF (α × State) → Prop}
theorem mixes_all : Mixes (All Q) := fun _ _ h v hv => by
  obtain ⟨c, hc, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; exact h c hc v hv
theorem mixes_told {β : Type} {P f : β → Prop} {q} : Mixes (Told P f q) := fun l _ h =>
  PMF.bind_const l q ▸ told_bind (q := fun _ => q) h
theorem ends_pure {x : α} (h : Q x s) : Ends C g a (pure x) s Q := fun v hv => by
  cases (PMF.mem_support_pure_iff _ _).1 hv; exact h
theorem ends_act (x : Code.Move Y) {k : x.Reply → Prog (Move Y) Reply α}
    (h : Φ ((Common.fixed g (Code.host C.X (C.O g a) x s.1)).bind fun v =>
      Common.fixed g ((k v.1).serve (host C.X (C.O g a)) (v.2, s.2)))) : Obeys C g a (act x >>= k) s Φ := by
  change Φ (Common.fixed g ((Prog.ask (R := Reply) (Sum.inl x) k).serve _ s))
  simp only [Prog.serve, host, Code.fixed_bind, Code.map_bind, PMF.bind_bind]
  simpa only [Common.fixed, PMF.pure_bind] using h
theorem ends_of (x : Code.Move Y) {k : x.Reply → Prog (Move Y) Reply α} {r s'}
    (e : Common.fixed g (Code.host C.X (C.O g a) x s.1) = PMF.pure (r, s')) (h : Obeys C g a (k r) (s', s.2) Φ) :
    Obeys C g a (act x >>= k) s Φ := ends_act x (by rw [e, PMF.pure_bind]; exact h)
theorem ends_look (z : Nilas.Point Bytes Y.row.b) {k : z.Ans → Prog (Move Y) Reply α} (h : Obeys C g a (k (g z)) s Φ) :
    Obeys C g a (act (.point z) >>= k) s Φ := ends_of (.point z) rfl h
theorem ends_seen (z : Nilas.Point Bytes Y.row.b) (hz : Encodable Y.set z) {k : z.Ans → Prog (Move Y) Reply α}
    (h : Obeys C g a (k (seen C g a z)) s Φ) : Obeys C g a (act (.point z) >>= k) s Φ := ends_look z (C.tables g a z hz ▸ h)
theorem ends_sig (b : Rho × Mat) (m : Bytes) {k : Sig → Prog (Move Y) Reply α}
    (h : Obeys C g a (k (zeroAt (fun y => g (.h y)) b m)) s Φ) : Obeys C g a (zeroSig (fun x => act (.point (.h x))) b m >>= k) s Φ :=
  ends_look (.h _) (ends_look (.h _) (ends_look (.h _) h))
theorem ends_leak {ℓ r} (e : s.1.runs ℓ = some r) {k : Option (Dig × Draws) → Prog (Move Y) Reply α}
    (h : Obeys C g a (k (some ((s.1.parties.map (·.lasting)).getD r.p 0, r.share, r.nonces))) (s.1, ℓ :: s.2) Φ) :
    Obeys C g a (leak ℓ >>= k) s Φ := by
  change Φ (Common.fixed g ((Prog.ask (R := Reply) (Sum.inr ℓ) k).serve _ s))
  simp only [Prog.serve, host, e]
  exact h
theorem offer_drawn (ok : Y.Ok) (p : ℕ) {x : Slice U8} {i : U8} {id : certificate.Identity} {L}
    (hl : Listed Y (bytes x.val) i.val (bytes id.public.val)) (hL : (listOf (bytes x.val)).1 = L) (seed lasting : Dig) (D : Fresh) :
    ∃ v r, @offer (C.X (drawing (C.O g a) seed D)) (C.O g a).domain (seed, D) lasting p id x i = some (v, some r) ∧
      At C g a p id L r (run (seen C g a) p i.val L (Y.shareFrom D).1 (Y.shareFrom D).2 none none (fun _ => none) 0 0) 0 ∧
      r.share.2 = D := by
  subst hL
  obtain ⟨wf, hset, hT, hkey⟩ := hl
  have runs := (C.runs g a).2 seed D
  obtain ⟨-, -, ⟨-, -, hg⟩, -, H⟩ := claim.2.2.2.2.2.2 (drawing (C.O g a) seed D)
  obtain ⟨res, e1, h1⟩ := spec_imp_exists (hg _ x (arr 32#usize (C.O g a).domain) runs (fixed_arr 32#usize _))
  rcases res with grp | k
  swap; · exact absurd wf h1.2
  obtain ⟨-, hrow, hgrp⟩ := h1
  rw [hT] at hrow hgrp
  have hr := rowIs_of ok hrow
  have hgrp := hgrp Y.row.share Y.row.nonce
  rw [paramsOf_eq hr, hset] at hgrp
  obtain ⟨res, e2, h2⟩ := spec_imp_exists ((H Y.set Y.P _).1 _ grp i (arr 64#usize seed) (arr 64#usize lasting) p runs hgrp)
  rcases res with ⟨y, reply⟩ | k
  swap
  · refine absurd ?_ h2.2
    unfold Nilas.Committee.key at hkey
    split at hkey; · cases hkey
    have := (List.getElem?_eq_some_iff.1 hkey).1
    have := hgrp.1.2.2.2.2
    omega
  simp only [bytes_arr64, shareDraw_drawing hr, ans_drawing, aOf_drawing] at h2
  rw [shareFrom_eq ok D]
  generalize Code.shareOf Y.row D = dd at h2 ⊢
  obtain ⟨-, h2⟩ := h2
  split at h2
  swap; · exact h2.elim
  next r cm body e =>
  obtain rfl := (Prod.mk.inj (Option.some.inj e)).1
  exact ⟨some (.Ok (bytes reply.val)), ⟨p, id, grp, .offer y, fun _ => none, [], (seed, D), fun _ => none⟩,
    by simp only [offer, value_ok e1, value_ok e2, Option.bind_some, Option.map_some],
    ⟨rfl, rfl, (groupIs_drawing ..).1 hgrp, rfl, (holdsOffer_drawing ..).1 h2.1⟩, rfl⟩
theorem obeys_offer (mix : Mixes Φ) (ok : Y.Ok) (p : ℕ) {x : Slice U8} {i : U8} (n : ℕ) (hn : i.val = n) {seed lasting id L}
    {k : Said → Prog (Move Y) Reply α} (hp : s.1.parties[p]? = some ⟨seed, lasting, some id⟩) (hc : p ∉ s.1.corrupt)
    (hl : Listed Y (bytes x.val) n (bytes id.public.val)) (hL : (listOf (bytes x.val)).1 = L)
    (h : ∀ D v r, At C g a p id L r (run (seen C g a) p n L (Y.shareFrom D).1 (Y.shareFrom D).2 none none (fun _ => none) 0 0) 0 →
      r.share.2 = D → Obeys C g a (k v) ({ s.1 with runs := update s.1.runs s.1.next (some r), next := s.1.next + 1 }, s.2) Φ) :
    Obeys C g a (act (.offer p x i) >>= k) s Φ := ends_act _ <| mix _ _ fun w hw => by
  subst hn
  simp only [Code.host, hp, if_pos (And.intro hc hl)] at hw
  obtain ⟨sd, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨D, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨v, r, e, hr, hd⟩ := offer_drawn (g := g) (a := a) ok p hl hL sd lasting D
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
  have := h D v r hr hd
  split <;> rename_i c <;> cases e.symm.trans c
  exact this
theorem ends_offer (ok : Y.Ok) (p : ℕ) {x : Slice U8} {i : U8} (n : ℕ) (hn : i.val = n) {seed lasting id L}
    {k : Said → Prog (Move Y) Reply α} (hp : s.1.parties[p]? = some ⟨seed, lasting, some id⟩) (hc : p ∉ s.1.corrupt)
    (hl : Listed Y (bytes x.val) n (bytes id.public.val)) (hL : (listOf (bytes x.val)).1 = L)
    (h : ∀ D v r, At C g a p id L r (run (seen C g a) p n L (Y.shareFrom D).1 (Y.shareFrom D).2 none none (fun _ => none) 0 0) 0 →
      r.share.2 = D → Ends C g a (k v) ({ s.1 with runs := update s.1.runs s.1.next (some r), next := s.1.next + 1 }, s.2) Q) :
    Ends C g a (act (.offer p x i) >>= k) s Q := obeys_offer mixes_all ok p n hn hp hc hl hL h
variable {ℓ : ℕ} {r : Run} (hr : s.1.runs ℓ = some r) (hc : r.p ∉ s.1.corrupt) {k : Said → Prog (Move Y) Reply α}
include hr hc
theorem ends_open {τ v r'} {request : Slice U8} (hs : Code.Short request) (e : @«open» (C.X (C.O g a)) request τ r = some (v, r'))
    (h : Obeys C g a (k v) ({ s.1 with runs := update s.1.runs ℓ (some r') }, s.2) Φ) :
    Obeys C g a (act (.open ℓ request τ) >>= k) s Φ := by
  refine ends_of _ ?_ h
  simp only [Code.host, if_pos hs, onRun, hr, if_neg hc, e]
  rfl
theorem ends_finish {request} {σ : Coins → Option Bytes} {P f} {q : Coins → PMF Prop}
    (e : ∀ rnd, ∃ r', @finish (C.X (C.O g a)) request rnd r = some (some ((σ rnd).elim (.Err .Identity) .Ok), r'))
    (yes : ∀ rnd v r', σ rnd = some v → Obeys C g a (k (some (.Ok v)))
      ({ s.1 with runs := update s.1.runs ℓ (some r'), coins := (r.p, rnd) :: s.1.coins }, s.2) (Told P f (q rnd)))
    (no : ∀ rnd r', σ rnd = none → Obeys C g a (k (some (.Err .Identity)))
      ({ s.1 with runs := update s.1.runs ℓ (some r') }, s.2) (Told P f (q rnd))) :
    Obeys C g a (act (.finish ℓ request) >>= k) s (Told P f ((unif Coins).bind q)) := ends_act _ <| by
  change Told P f _ (((unif Coins).bind fun rnd => PMF.pure _).bind _)
  rw [PMF.bind_bind]
  refine told_bind fun rnd _ => ?_
  rw [PMF.pure_bind]
  obtain ⟨r', e⟩ := e rnd
  simp only [onRun, hr, if_neg hc, e]
  rcases c : σ rnd with _ | v
  exacts [no rnd r' c, yes rnd v r' c]
omit hr hc

/-! ## Two Leaks before Open -/
theorem burglar_run (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) {s₀ s₁ l₀ l₁ i₀ i₁} :
    let x₀ : Party := ⟨s₀, l₀, some i₀⟩; let x₁ : Party := ⟨s₁, l₁, some i₁⟩
    Paired C g a s₀ s₁ i₀ i₁ →
    Obeys C g a (burglar Y (a, [x₀.key, x₁.key])) (⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []) (Told
      (fun r => r.2.1.broke = false ∧ r.2.1.corrupt = [] ∧ r.2.1.log = [] ∧ r.2.2 = [1, 0] ∧
        (r.2.1.coins.length = 2 → (∃ v, @verdict (C.X (C.O g a)) r.1 = some (some v)) ∧ @wins Y (C.X (C.O g a)) r.1 r.2.1))
      (·.2.1.coins.length = 2) (vouching C g a i₀ i₁)) := by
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
  unfold burglar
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
  refine obeys_offer mixes_told ok 0 1 rfl rfl no (listed k₀) (congrArg Prod.fst eL) fun D₁ _ r₁ a₁ b₁ => ?_
  refine obeys_offer mixes_told ok 1 2 rfl rfl no (listed k₁) (congrArg Prod.fst eL) fun D₂ _ r₂ a₂ b₂ => ?_
  refine ends_leak (r := r₁) rfl (ends_leak (r := r₂) rfl ?_)
  simp only [Option.elim_some]
  rw [b₁, b₂]
  clear b₁ b₂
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

theorem leaksMustCount : LeaksMustCount := fun Y C hT ok hi => by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  · exact fun g a s₀ s₁ l₀ l₁ i₀ i₁ => burglar_run hT ok hi

/-! ## A win after a Leak -/
/-- The forgery loses once the one party counts as corrupt. -/
theorem lax_loses {T row} (h2 : 2 ≤ T) (h128 : T ≤ 128) (g : (laxly T row).Table) (a) (s : Code.State) (x : Party) (hb : s.broke = false)
    (hp : s.parties = [x]) (hc : 0 ∈ s.corrupt) : ¬ @wins (laxly T row) ((laxCalls T row).X ((laxCalls T row).O g a))
      (claimed T a (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] []))) s := by
  obtain ⟨st, e⟩ := lax_verdict h2 h128 g a
  obtain ⟨ll, -, eL⟩ := lax_list h2 h128
  have lc := cert_length T a
  have ls : (byteList (List.range' 1 T)).length = T := by rw [byteList, List.length_map, List.length_range']
  have d : (certBytes T a).drop (1 + T + 1952) = .replicate (17 + T * 4627) 0 := by
    rw [← List.drop_drop, Nat.add_comm 1 T, certBytes, List.drop_succ_cons, List.drop_left' ls, List.drop_left' (encode_len _)]
  have zero (n : ℕ) : number (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
  rintro (c | ⟨-, c⟩)
  · rw [hb] at c; cases c
  rw [e] at c
  simp only [claimed, slice_bytes (x := listBytes T) (by omega), slice_bytes (x := certBytes T a) (by omega), eL, d] at c
  obtain ⟨-, -, -, c | ⟨-, c⟩ | ⟨j, -, p, y, c, n, -⟩⟩ := c
  · exact c ⟨List.length_range', List.pairwise_lt_range' .., fun j hj => by
      have := List.mem_range'_1.1 hj; exact ⟨this.1, by show j ≤ T; omega⟩⟩
  · refine c ⟨_, if_pos ?_, ?_, Nat.zero_le _⟩
    · rw [List.getD_replicate _ (by omega), List.length_replicate]; exact ⟨by omega, by show 17 + 0 ≤ _; omega⟩
    · show number _ ≤ _
      rw [List.take_replicate, zero]; exact Nat.zero_le _
  · rw [hp] at c
    rcases p with _ | p
    exacts [n hc, nomatch c]
theorem after_run {T row} (h2 : 2 ≤ T) (h128 : T ≤ 128) (ok : (laxly T row).Ok) (g : (laxly T row).Table) (a c) :
    ∃ x, @enrol ((laxCalls T row).X ((laxCalls T row).O g a)) .MlDsa87 c = some x ∧
      Ends (laxCalls T row).toOutside g a (afterLeak T row (a, [x.key])) (⟨[x], [], fun _ => none, 0, [], false, []⟩, []) fun o s =>
        (s.2 = [0] ∧ s.1.broke = false ∧ s.1.corrupt = [] ∧ ∃ v, @verdict ((laxCalls T row).X ((laxCalls T row).O g a)) o = some (some v)) ∧
        @wins (laxly T row) ((laxCalls T row).X ((laxCalls T row).O g a)) o
          (@tested ((laxCalls T row).X ((laxCalls T row).O g a)) false o s) ∧
        ¬ @wins (laxly T row) ((laxCalls T row).X ((laxCalls T row).O g a)) o
          (@tested ((laxCalls T row).X ((laxCalls T row).O g a)) true o s) := by
  obtain ⟨⟨sd, l, id⟩, ex, hx⟩ := lax_enrol g a c
  refine ⟨_, ex, ?_⟩
  rcases id with _ | id
  · cases hx
  obtain ⟨ll, good, eL⟩ := lax_list h2 h128
  have el := slice_bytes (x := listBytes T) (by omega)
  refine ends_offer ok 0 1 rfl rfl List.not_mem_nil (by
    rw [Listed, el, eL]; exact ⟨good, rfl, rfl, (lax_key le_rfl (by omega)).trans (congrArg some hx.symm)⟩) rfl fun D _ r at₀ _ => ?_
  obtain ⟨st, e⟩ := lax_verdict h2 h128 g a
  refine ends_leak (r := r) rfl (ends_look (.h _) (ends_look (.h _) (ends_look (.h _) (ends_pure ⟨⟨rfl, rfl, rfl, _, e⟩, ?_,
    lax_loses h2 h128 g a _ _ rfl rfl (List.mem_append_left _ (List.mem_filterMap.2 ⟨0, .head _, congrArg some at₀.1⟩))⟩))))
  have no : ¬ Finished r st := fun ⟨⟨w, c⟩, _⟩ => by have := at₀.2.2.2; rw [c] at this; exact this
  have t : ∀ (o : Output) (u : State), @verdict ((laxCalls T row).X ((laxCalls T row).O g a)) o = some (some (List.range' 1 T, st)) →
      @tested ((laxCalls T row).X ((laxCalls T row).O g a)) false o u = exposed st u := fun o u e => by
    simp only [tested, Bool.false_eq_true, if_false, e]
  erw [t _ _ e]
  simp only [exposed, update_self, List.filterMap_cons, Option.filter_some, no, false_and, decide_false, Bool.false_eq_true,
    if_false, Option.map_none, List.filterMap_nil, List.nil_append]
  exact lax_wins h2 h128 g a _ hx
theorem winsAfterLeak : WinsAfterLeak := fun T row h2 ok => by
  have h128 : T ≤ 128 := by
    have a := List.find?_some ok
    have b : ∀ w ∈ ShortLived.rows, w.tMax ≤ 128 := by unfold ShortLived.rows; decide
    exact (of_decide_eq_true a).trans (b _ (List.mem_of_find?_eq_some ok))
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, laxCalls T row, and_assoc.1 ⟨?_, fun g a c => (after_run h2 h128 ok g a c).imp fun x h =>
    ⟨h.1, fun r hr => (h.2 r hr).1⟩⟩⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  have all (g : (laxly T row).Table) {α : Type} {P : Prop} (p : Nilas.Code Bytes row.b α) (k : α → Nilas.Code Bytes row.b Prop)
      (h : ∀ x ∈ (Common.fixed g p).support, Common.fixed g (k x) = PMF.pure P) : Common.fixed g (p >>= k) = PMF.pure P := by
    rw [ShortLived.Witness.fixed_bind, Common.bind_congr_support _ h, PMF.bind_const]
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have one (whole) (g : (laxly T row).Table) :
      Common.fixed g (game whole (laxCalls T row).toOutside g 1 (afterLeak T row)) = PMF.pure (whole = false) := by
    refine all g _ _ fun a _ => all g _ _ fun coins _ => ?_
    obtain ⟨x, ex, h⟩ := after_run h2 h128 ok g a (coins 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    cases whole
    · exact all g _ _ fun r hr => congrArg PMF.pure (propext (iff_of_true (h r hr).2.1 rfl))
    · exact all g _ _ fun r hr => congrArg PMF.pure (propext (iff_of_false (h r hr).2.2 nofun))
  simp [chance, one]

/-! ## The honest run -/
theorem unleak {X O} {α : Type} (p : Prog (Code.Move Y) Code.Move.Reply α) : ∀ s : State,
    ∀ r ∈ (Common.fixed g ((p.via fun x => leak 0 >>= fun _ => act x).serve (host X O) s)).support,
      (r.1, r.2.1) ∈ (Common.fixed g (p.serve (Code.host X O) s.1)).support := by
  induction p with
  | ret x => intro s r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw l k ih =>
    intro s r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b s r hr⟩
  | ask x k ih =>
    intro s r hr
    have : ∃ lk, r ∈ (Common.fixed g ((host X O (.inl x) (s.1, lk)).bind fun w =>
        ((k w.1).via fun x => leak 0 >>= fun _ => act x).serve (host X O) w.2)).support := by
      change r ∈ (Common.fixed g (Prog.bind (host X O (.inr 0) s) _)).support at hr
      simp only [host] at hr
      split at hr <;> exact ⟨_, hr⟩
    obtain ⟨lk, hr⟩ := this
    simp only [host, Code.fixed_bind, Code.map_bind, PMF.bind_bind] at hr
    obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    simp only [Common.fixed, PMF.pure_bind] at hr
    exact (Code.fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨w, hw, ih w.1 (w.2, lk) r hr⟩
/-- Each path ends with the corruption of party 0, whose reply is the second part of the result. -/
inductive Last {β : Type} : Prog (Code.Move Y) Code.Move.Reply (β × (Code.Move.corrupt (Y := Y) 0).Reply) → Prop
  | stop (l) : Last (.ask (.corrupt 0) fun v => .ret (l, v))
  | ask (x k) : (∀ r, Last (k r)) → Last (.ask x k)
theorem Last.shows {X O} {β : Type} {p} (h : Last (Y := Y) (β := β) p) : ∀ s, ∀ r ∈ (Common.fixed g (p.serve (Code.host X O) s)).support,
    r.1.2 = (r.2.parties[0]?).map fun x => (x.kept, coinsOf 0 r.2.coins, (List.range r.2.next).filterMap fun ℓ =>
      ((r.2.runs ℓ).filter (·.p = 0)).map fun r => (r.share, r.nonces)) := by
  induction h with
  | stop l =>
    intro s r hr
    simp only [Prog.serve, Code.host] at hr
    split at hr <;> cases (PMF.mem_support_pure_iff ..).1 hr <;> simp only [*] <;> rfl
  | ask x k _ ih =>
    intro s r hr
    obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((Code.fixed_bind ..) ▸ hr)
    exact ih w.1 w.2 r hr
theorem last_honest (i) : Last (honest Y i) := by
  repeat first | exact .stop _ | refine .ask _ _ fun _ => ?_
theorem leakRuns : LeakRuns := fun row ok => by
  refine ⟨⟨apartCalls row⟩, fun C g a c₀ c₁ ha ne => ?_⟩
  obtain rfl : ShortLived.rows[0] = row := Option.some.inj ok
  have made (seed) : madeOf C g seed = some (seedKey seed, []) := by
    have e : PMF.pure (some (seedKey seed, [])) = PMF.pure (madeOf C g seed) :=
      (C.keys g seed).choose_spec.choose_spec.1
    have := congrArg PMF.support e
    rw [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at this
    exact this.symm
  have apart (seed) : rhoOf C g seed ≠ a.1 := fun e => ha (by
    have := (((C.keys g seed).choose_spec.choose_spec.2 (0, 0) fun c => ha (e.symm.trans c)).2 _ (made seed)).1
    rw [← e, rhoOf, ← this]
    exact fix_append _ _)
  obtain ⟨ps, e, k, good⟩ := enrol_all C g a claim [c₀, c₁] fun c _ => apart c.1
  simp only [List.map_cons, List.map_nil, keyFrom, made, Option.map_some, Option.getD_some] at k
  have pk : ps.map Party.key = [seedKey c₀.1, seedKey c₁.1] :=
    (List.map_map (g := Prod.fst) (f := fun x : Party => (x.key, x.kept))).symm.trans (congrArg (List.map Prod.fst) k)
  refine ⟨ps, e, fun r hr => ?_⟩
  rw [leaking, seq_bind, Code.serve_bind, Code.fixed_bind] at hr
  obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have hw' := unleak _ _ w hw
  have sh := (last_honest _).shows _ _ hw'
  obtain ⟨v, hv, e1, rel⟩ := mem_of_coupled (run_follows C g a ps (fun x => follows claim _ C g a ps x ok good) _
    ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩ ⟨keysOf ps, [], fun _ => none, 0, []⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩) hw'
  rw [k, pk] at hv
  obtain ⟨⟨h1, h2, kept, coins, share, nonces, h3, h4, -⟩, h5, h6⟩ := model_run_on rfl rfl (by decide) (by decide) (by decide)
    (seedKey_length _) (seedKey_length _)
    (fun c => ne (List.ofFn_injective (List.append_cancel_right (List.append_cancel_left c)))) _ _ (fun p hp msg σ hσ => by
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals
        obtain ⟨rnd, -, hσ⟩ := (PMF.mem_support_bind_iff _ _ _).1 hσ
        cases (PMF.mem_support_pure_iff _ _).1 hσ; rfl) v hv
  dsimp only at e1 sh rel
  rcases both ps rel 0 with ⟨-, n⟩ | ⟨x, y, z, d1, -, d3, d⟩
  · rw [n] at h5; cases h5
  have p0 : x.p = 0 := d.2.1.symm.trans (by rw [d3] at h5; exact Option.some.inj h5)
  change r ∈ (Common.fixed g (Prog.bind (host C.X (C.O g a) (.inr 0) w.2) _)).support at hr
  simp only [host, d1] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  rw [← e1] at h1 h3
  refine ⟨h1, rel.sound, by rw [rel.log, List.length_map, h2], List.mem_cons_self, kept, coins, share, nonces, h3, ?_, h4⟩
  rw [h3, rel.next, h6] at sh
  obtain ⟨u, eu, sh⟩ := Option.map_eq_some_iff.1 sh.symm
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.filterMap_cons, d1, Option.filter_some, p0,
    decide_true, if_true, Option.map_some, Prod.mk.injEq] at sh
  obtain ⟨rfl, -, sh⟩ := sh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj sh).1
  rw [p0, List.getD_eq_getElem?_getD, List.getElem?_map, eu]; rfl
end Refine.Nilas.Leaky
