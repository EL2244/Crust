import Refine.Chain.Game
import Refine.Chain.Proof.Client
import Refine.Chain.Proof.Evidence
import Refine.Chain.Proof.Encoding
import Consensus.Main
/-! # The game played with the code is the model's game -/
noncomputable section
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common chain_core
open _root_.Consensus (Suite Header Term Cert Setting Log Call Reason Allowed Accepted Did Passes Forked Framed Trusted
  FinalUnder quorum epochOf leaves_bind leaves_mono leaves_true)

/-! ## Programs -/

section Programs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {f g : α → Prog Q R β}
    (h : ∀ a, P a → f a = g a) : p.bind f = p.bind g := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))

theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  rw [_root_.Consensus.map_eq, _root_.Consensus.serve_bind, _root_.Consensus.map_eq]; rfl

theorem got_of {r : Result α} {P : α → Prop} (h : r ⦃ x => P x ⦄) : ∃ x, got r = some x ∧ P x := by
  obtain ⟨y, hy, hp⟩ := spec_imp_exists h
  have e : ∃ x, r = .ok x := ⟨y, hy⟩
  refine ⟨e.choose, dif_pos e, ?_⟩
  have := e.choose_spec ▸ h
  exact (spec_ok _).1 this
end Programs

/-! ## What the code decides, the model allows -/

variable {G : Setting} {log : Log} {ns : Nodes}

def Seated (log : Log) (h : Header) : Prop := Did log (.launch h) ∨ ∃ T, Accepted log T h
theorem Seated.cons {h : Header} (hs : Seated log h) (x) : Seated (x :: log) h :=
  hs.imp (fun ⟨r, m⟩ => ⟨r, List.mem_cons_of_mem _ m⟩) fun ⟨T, w, r, m⟩ => ⟨T, w, r, List.mem_cons_of_mem _ m⟩

/-- Each node holds its term, and the term is seated. -/
def Fine (G : Setting) (ns : Nodes) (log : Log) : Prop :=
  ∀ a ∈ ns, (∃ top, InTerm G.toSuite a.1 G.length a.2 top) ∧ Seated log a.2.turn
theorem Fine.cons (h : Fine G ns log) (x) : Fine G ns (x :: log) := fun a ha => ⟨(h a ha).1, (h a ha).2.cons x⟩
theorem Fine.set (h : Fine G ns log) (k : ℕ) {c T top} (hc : InTerm G.toSuite c G.length T top)
    (hs : Seated log T.turn) : Fine G (ns.set k (c, T)) log := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ ⟨⟨top, hc⟩, hs⟩

/-- The model allows the move, and would sign the same message. -/
def Move.Right (G : Setting) (log : Log) (m : Move) : Prop :=
  Allowed G log m.entry ∧ ∀ i msg, m.signs = some (i, msg) → m.entry.act G = call (.sign i msg)
def Verdict (G : Setting) (log : Log) (r : Option Move × Nodes) : Prop :=
  (∀ m, r.1 = some m → m.Right G log ∧ ∀ y, Fine G r.2 ((m.entry, y) :: log)) ∧ (r.1 = none → Fine G r.2 log)

theorem verdict_none (h : Fine G ns log) : Verdict G log (none, ns) := ⟨nofun, fun _ => h⟩
theorem verdict_when {p : Prop} {m : Move} (h : Fine G ns log) (hp : p → m.Right G log) :
    Verdict G log (if p then some m else none, ns) := by
  split
  · next hp' => exact ⟨fun _ e => Option.some.inj e ▸ ⟨hp hp', fun _ => h.cons _⟩, nofun⟩
  · exact verdict_none h
theorem right_of {c : Call} (h : Allowed G log c) : Move.Right G log { entry := c } := ⟨h, nofun⟩

theorem certOf_eq {T : Term} {count : ℕ} {l : Slice Std.U8} {c : Cert} (h : Listed T.size count (Rust.bytes l.val) c) :
    certOf T count l = c := by
  have e : ∃ c, Listed T.size count (Rust.bytes l.val) c := ⟨c, h⟩
  rw [certOf, dif_pos e]; exact listed_unique e.choose_spec h

theorem allowed_final {T h v u} {l : Slice Std.U8} (hfit : T.Fits G.toSuite) (hs : Seated log T.turn)
    (hf : Finalizes G.toSuite G.length T h v u (Rust.bytes l.val)) :
    Allowed G log (.accept T h (.finalized (.ofNat _ (epochOf G.length h.height)) v u (certOf T (quorum T.size) l))) := by
  obtain ⟨_, c, hl, hp⟩ := hf
  rw [certOf_eq hl]
  refine ⟨hfit, hs, fun x hx => ?_, hl.2.1.ge⟩
  cases List.mem_singleton.1 hx
  exact hp

theorem allowed_told {T h count} {l : Slice Std.U8} (hfit : T.Fits G.toSuite) (hs : Seated log T.turn)
    (hf : Attests G.toSuite T h count (Rust.bytes l.val)) :
    Allowed G log (.accept T h (.attested (certOf T count l))) := by
  obtain ⟨hlow, _, hdom, c, hl, hp⟩ := hf
  rw [certOf_eq hl]
  refine ⟨hfit, hs, fun x hx => ?_, (hl.2.1 ▸ hlow :), hdom⟩
  cases List.mem_singleton.1 hx
  exact hp

theorem body_fits {s : vote.Subject} {y : alloc.vec.Vec Std.U8} (hy : Rust.bytes y.val = (toSubject s).body)
    (hs : payloadLength s + 90 ≤ Usize.max) : y.deref.val.length + 65 ≤ Usize.max := by
  have := Reading.body_length s
  rw [← hy, Rust.bytes_length] at this
  rw [Rust.deref_val]; omega

theorem own_committee (c : client.Client) : client.Client.impl.committee c ⦃ K => K = c.committee ⦄ :=
  (spec_ok _).2 rfl
theorem own_domain (c : client.Client) : client.Client.impl.domain c ⦃ d => d = c.domain ⦄ := (spec_ok _).2 rfl
theorem dig_injective {a b : Array Std.U8 48#usize} (h : dig a = dig b) : a = b := by
  exact Std.Array.ext a b (Reading.dig_eq.1 h)

variable [Ext]

theorem checked_spec {S : Suite} (hA : Agrees S) {c L T top} (hc : InTerm S c L T top)
    (lists : List (vote.Subject × Slice Std.U8)) (hs : ∀ x ∈ lists, payloadLength x.1 + 90 ≤ Usize.max) :
    checked c.committee c.domain lists ⦃ b => b = true → ∀ x ∈ lists, Passes S T (toSubject x.1) (certOf T (quorum T.size) x.2) ∧
      quorum T.size ≤ (certOf T (quorum T.size) x.2).length ⦄ := by
  obtain ⟨h1, h2, h3, hdom, hseats, hF, hfit⟩ := hc
  induction lists with
  | nil => exact (spec_ok _).2 fun _ _ hx => by cases hx
  | cons x rest ih =>
    have hx := hs x List.mem_cons_self
    unfold checked
    refine spec_bind (committee_size_spec c.committee) fun n hn => ?_
    rw [hseats] at hn
    refine spec_bind (quorum_spec n (hn ▸ hfit.2.2.1)) fun q hq => ?_
    refine spec_bind (body_spec x.1 (by omega)) fun y hy => ?_
    refine spec_bind (list_check_spec hA _ _ _ q x.2 hF (body_fits hy hx)) fun good hgood => ?_
    refine spec_bind (ih fun z hz => hs z (List.mem_cons_of_mem _ hz)) fun more hmore => (spec_ok _).2 fun hb z hz => ?_
    rw [Bool.and_eq_true] at hb
    rcases List.mem_cons.1 hz with rfl | hz
    · obtain ⟨cert, hl, hp⟩ := (hgood.2 T _ hseats hdom (by rw [Rust.deref_val, hy])).1 hb.1
      rw [hq, hn] at hl
      rw [certOf_eq hl]
      exact ⟨hp, hl.2.1.ge⟩
    · exact hmore hb.2 z hz

theorem use_spec (d : Array Std.U8 48#usize) (j : Std.Usize) (u : Use) (hu : (Drive.use 0 d j u).Small) :
    u.body ⦃ y => y.deref.val.length + 65 ≤ Usize.max ∧ ∃ k rest, 3 < k ∧ Rust.bytes y.val = k :: rest ⦄ := by
  have big := Rust.usize_big
  have len : ∀ {y : alloc.vec.Vec Std.U8} {l : Bytes}, Rust.bytes y.val = l → y.deref.val.length = l.length :=
    fun e => by rw [Rust.deref_val, ← e, Rust.bytes_length]
  cases u with
  | item h x =>
    have hx : x.val.length + 90 ≤ Usize.max := hu
    refine spec_mono (item_spec h x (by omega)) fun y hy => ⟨?_, 4, _, by decide, hy⟩
    rw [len hy]; simp [_root_.Consensus.length_be]; omega
  | post x =>
    have hx : x.val.length + 90 ≤ Usize.max := hu
    refine spec_mono (post_spec x (by omega)) fun y hy => ⟨?_, 5, _, by decide, hy⟩
    rw [len hy]; simp; omega
  | change x =>
    refine spec_mono (change_spec x) fun y hy => ⟨?_, 6, _, by decide, hy⟩
    rw [len hy, List.length_cons, (dig x).2]; omega
  | ready x =>
    refine spec_mono (ready_spec x) fun y hy => ⟨?_, 7, _, by decide, hy⟩
    rw [len hy, List.length_cons, (dig x).2]; omega

theorem judge_spec (hA : Agrees G.toSuite) (hf : Fine G ns log) (x : Drive) (hx : x.Small) :
    judge G log ns x ⦃ r => Verdict G log r ⦄ := by
  have node : ∀ (k : ℕ) (f : client.Client → Term → Result (Option Move × Nodes)),
      (∀ c T top, InTerm G.toSuite c G.length T top → Seated log T.turn → f c T ⦃ r => Verdict G log r ⦄) →
      ns.at k f ⦃ r => Verdict G log r ⦄ := by
    intro k f h
    unfold Nodes.at
    split
    · next a ha =>
      obtain ⟨⟨top, hc⟩, hs⟩ := hf a (List.mem_of_getElem? ha)
      exact h _ _ top hc hs
    · exact (spec_ok _).2 (verdict_none hf)
  have big := Rust.usize_big
  unfold judge
  cases x with (dsimp only)
  | model c => exact (spec_ok _).2 (verdict_when hf right_of)
  | start L h input =>
    refine spec_bind (client_start_spec hA L h input) fun r hr => (spec_ok _).2 (verdict_none fun a ha => ?_)
    rcases List.mem_append.1 ha with ha | ha
    · exact hf a ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      split at hc
      · next hs =>
        obtain ⟨K, _, hK⟩ := hr.2 c (Option.mem_toList.1 hc)
        have e : toCommittee c.committee = K := hK.2.2.2.2.1
        exact ⟨⟨_, by rw [e, ← hs.1]; exact hK⟩, hs.2⟩
      · cases hc
  | finalized k h v u l =>
    refine node k _ fun c T top hc hs => spec_bind (finalized_spec hA c _ T top h v u l hc) fun b hb => ?_
    exact (spec_ok _).2 (verdict_when hf fun e => right_of (allowed_final hc.2.2.2.2.2.2 hs (hb.1 e)))
  | attested k h count l =>
    refine node k _ fun c T top hc hs => spec_bind (attested_spec hA c _ T top h count l hc) fun b hb => ?_
    exact (spec_ok _).2 (verdict_when hf fun e => right_of (allowed_told hc.2.2.2.2.2.2 hs (hb.1 e)))
  | step k h v u l =>
    refine node k _ fun c T top hc hs => spec_bind (step_spec hA c _ T top h v u l hc) fun r hr => ?_
    exact (spec_ok _).2 (verdict_when (hf.set k hr.2 hs) fun e =>
      right_of (allowed_final hc.2.2.2.2.2.2 hs (hr.1.1 e).1))
  | stepAttested k h count l =>
    refine node k _ fun c T top hc hs => spec_bind (step_attested_spec hA c _ T top h count l hc) fun r hr => ?_
    exact (spec_ok _).2 (verdict_when (hf.set k hr.2 hs) fun e =>
      right_of (allowed_told hc.2.2.2.2.2.2 hs (hr.1.1 e).1))
  | turn k h l input =>
    refine node k _ fun c T top hc hs => spec_bind (turn_spec hA c _ T top h l input hc) fun r hr => (spec_ok _).2 ?_
    by_cases e : r.1 = true
    · obtain ⟨K, _, hK⟩ := hr.2.1 e
      have eK : toCommittee r.2.committee = K := hK.2.2.2.2.1
      simp only [e, if_true]
      refine ⟨fun m em => ?_, nofun⟩
      cases em
      refine ⟨right_of (allowed_told hc.2.2.2.2.2.2 hs (hr.1.1 e).1), fun y => ?_⟩
      exact (hf.cons _).set k (eK ▸ hK) (.inr ⟨T, _, y, List.mem_cons_self⟩)
    · simp only [e]
      exact verdict_none (hf.set k (hr.2.2 (by simpa using e) ▸ hc) hs)
  | accuse k j s sig s' sig' =>
    refine node k _ fun c T top hc hs => spec_bind (own_committee c) fun K hK => spec_bind (own_domain c) fun d hd => ?_
    subst hK hd
    refine spec_bind (evidence_check_spec hA _ _ j s s' sig sig' hx.1 hx.2) fun b hb => ?_
    exact (spec_ok _).2 (verdict_when hf fun e =>
      right_of ⟨hc.2.2.2.2.2.2, (hb.2 T hc.2.2.2.2.1 hc.2.2.2.1).1 e⟩)
  | vote i k j L s block parent lists =>
    refine node k _ fun c T top hc hs => ?_
    split
    case isTrue => exact (spec_ok _).2 (verdict_none hf)
    case isFalse hL =>
    have hL : L.val = G.length := not_not.1 hL
    have h2 : 2 ≤ L.val := hL ▸ hc.2.1
    have hx1 : payloadLength s + 90 ≤ Usize.max := hx.1
    refine spec_bind (own_committee c) fun K hK => spec_bind (own_domain c) fun d hd => ?_
    subst hK hd
    refine spec_bind (checked_spec hA hc lists hx.2) fun good hgood => ?_
    refine spec_bind (header_digest_spec hA block) fun x hx' => spec_bind (header_digest_spec hA parent) fun y hy' => ?_
    refine spec_bind (epoch_spec L block.height (by omega)) fun e he => ?_
    refine spec_bind (follows_spec hA L parent block) fun link hlink => ?_
    refine spec_bind (is_last_spec L block.height (by omega)) fun last hlast => ?_
    refine spec_bind (body_spec s (by omega)) fun b hb => ?_
    refine spec_bind (message_model_spec G.toSuite c.domain j b.deref T (toSubject s) hc.2.2.2.1
      (by rw [Rust.deref_val, hb]) (body_fits hb hx1)) fun m hm => (spec_ok _).2 (verdict_when hf ?_)
    rintro ⟨hlive, hholds, hg, hrule⟩
    refine ⟨⟨hlive, hc.2.2.2.2.2.2, hholds, fun z hz => ?_, ?_⟩, fun i' msg e => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact hgood hg w hw
    · cases s with
      | Notarize p =>
        obtain ⟨⟨f1, f2, f3⟩, v1, v2, v3⟩ := hrule
        rw [hy'] at v3
        refine ⟨hx' ▸ f1, hL ▸ he.symm.trans f2, v1, v2, v3, f3.imp (hlink.2 G rfl hL.symm h2).1 fun r => ?_⟩
        exact ⟨congrArg toHeader r.1, hL ▸ hlast.1 r.2⟩
      | _ => exact hrule
    · cases e
      rw [hm]; rfl
  | attest i k j block =>
    refine node k _ fun c T top hc hs => spec_bind (own_domain c) fun d₀ hd₀ => ?_
    subst hd₀
    refine spec_bind (header_digest_spec hA block) fun d hd => ?_
    have hl : d.to_slice.val.length = 48 := by simp
    refine spec_bind (attestation_spec block.height d.to_slice (by omega)) fun y hy => ?_
    have hy' : Rust.bytes y.val = (_root_.Consensus.Subject.attest (num block.height) (dig d).1).body := by
      rw [hy]; simp [dig]
    have hlen : y.deref.val.length = 57 := by
      rw [Rust.deref_val, ← Rust.bytes_length, hy']
      simp [_root_.Consensus.Subject.body, _root_.Consensus.length_be, (dig d).2]
    refine spec_bind (message_model_spec G.toSuite c.domain j y.deref T _ hc.2.2.2.1 (by rw [Rust.deref_val, hy'])
      (by omega)) fun m hm => (spec_ok _).2 (verdict_when hf ?_)
    rintro ⟨hlive, hholds, hacc⟩
    refine ⟨⟨hlive, hc.2.2.2.2.2.2, hholds, nofun, hacc.imp_right fun ne e =>
      ne (dig_injective (e.trans hc.2.2.2.1.symm)), rfl, congrArg (·.1) hd⟩, fun i' msg e => ?_⟩
    cases e
    rw [hm]; rfl
  | use i d j u =>
    refine spec_bind (use_spec d j u (by cases u <;> exact hx)) fun y hy => ?_
    refine spec_bind (message_spec d j y.deref hy.1) fun m hm => (spec_ok _).2 (verdict_when hf fun hlive => ?_)
    obtain ⟨k, rest, hk, e⟩ := hy.2
    refine right_of ⟨hlive, ?_⟩
    rw [hm, Rust.deref_val, e]
    exact kinds_not_votes _ _ k rest hk

/-! ## The two games -/

/-- How a state of the relay and the model's log read as a state of the host. -/
abbrev merge {α : Type} (r : (α × Nodes × Log) × Log) : α × Nodes × Log × Bool := (r.1.1, r.1.2.1, r.2, false)

theorem host_step (hA : Agrees G.toSuite) (hf : Fine G ns log) (x : Drive) :
    host G x (ns, log, false) = merge <$> (relay G x (ns, log)).serve (_root_.Consensus.answer G) log ∧
    Leaves (fun r => r.1.2.2 = r.2 ∧ Fine G r.1.2.1 r.2) ((relay G x (ns, log)).serve (_root_.Consensus.answer G) log) := by
  unfold host relay
  split
  case isFalse => exact ⟨rfl, rfl, hf⟩
  case isTrue hx =>
  obtain ⟨⟨m, ns'⟩, e, hv⟩ := got_of (judge_spec hA hf x hx)
  simp only [e]
  cases m with
  | none => exact ⟨rfl, rfl, hv.2 rfl⟩
  | some m =>
    obtain ⟨⟨hall, hsign⟩, hnext⟩ := hv.1 m rfl
    simp only [serve_map, _root_.Consensus.call_eq, _root_.Consensus.serve_ask, _root_.Consensus.serve_ret, _root_.Consensus.answer,
      if_pos hall]
    simp only [_root_.Consensus.map_eq, _root_.Consensus.bind_eq, _root_.Consensus.pure_eq, _root_.Consensus.bind_assoc',
      _root_.Consensus.ret_bind]
    refine ⟨congrArg _ (funext fun _ => ?_), leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun r _ => ⟨rfl, hnext r⟩⟩
    split
    · next i msg e => rw [hsign i msg e]; rfl
    · rfl

theorem serve_host {α : Type} (hA : Agrees G.toSuite) (A : Prog Drive (fun _ => Option Bytes) α) (hf : Fine G ns log) :
    A.serve (host G) (ns, log, false) =
      merge <$> (A.serve (relay G) (ns, log)).serve (_root_.Consensus.answer G) log := by
  induction A generalizing ns log with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b hf)
  | ask x k ih =>
    obtain ⟨e, hl⟩ := host_step hA hf x
    rw [_root_.Consensus.serve_ask, _root_.Consensus.serve_ask, e, _root_.Consensus.serve_bind]
    simp only [_root_.Consensus.map_eq, _root_.Consensus.bind_assoc', _root_.Consensus.ret_bind]
    refine bind_congr_leaves hl ?_
    rintro ⟨⟨y, ns', log'⟩, log''⟩ ⟨e', h⟩
    cases (e' : log' = log'')
    exact ih y h

theorem same (hA : Agrees G.toSuite) (n : ℕ) (A : Driver) : Same G n A := by
  unfold Same playCode _root_.Consensus.play _root_.Consensus.run lifted
  rw [serve_host hA A (fun _ h => by cases h), serve_map, serve_map, serve_map, serve_map]
  simp only [_root_.Consensus.map_eq, _root_.Consensus.bind_assoc', _root_.Consensus.ret_bind]

theorem one_call (A : Driver) : OneCall G A := fun _ hA =>
  _root_.Consensus.calls_map (_root_.Consensus.calls_serve (fun x s => by
    unfold relay
    split
    · split
      · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
      all_goals trivial
    · trivial) hA _) _

theorem bounded (hA : Agrees G.toSuite) (hL : 2 ≤ G.length) (n : ℕ) (A : Driver) : Bounded G n A := by
  have e : ∀ E : Log × Bool → Prop, E <$> playCode G n A =
      (fun log => E (log, false)) <$> _root_.Consensus.play G n (lifted G A) := fun E => by
    rw [same hA n A]
    simp only [_root_.Consensus.map_eq, _root_.Consensus.bind_assoc', _root_.Consensus.ret_bind]
  refine ⟨?_, ?_⟩ <;> rw [e]
  · simpa only [Bool.false_eq_true, false_or] using _root_.Consensus.safety G n (lifted G A) hL
  · exact _root_.Consensus.finalityOfTrusted G n (lifted G A) hL

omit [chain_core.Ext] in
theorem carried_to_code : Carried := fun _ _ hA hL n A => ⟨same hA n A, one_call A, bounded hA hL n A⟩

end Refine.Chain
end
