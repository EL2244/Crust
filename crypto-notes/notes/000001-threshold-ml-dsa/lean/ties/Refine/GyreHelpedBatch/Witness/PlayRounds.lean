import Refine.GyreHelpedBatch.Witness.PlayNice
import Refine.GyreHelpedBatch.Witness.PlayTrace
import Refine.GyreHelpedBatch.Witness.Engine
import Refine.GyreHelpedBatch.Proof.Play.Slots
/-! # One round of all honest helpers, under oracles that give zero -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)

/-- The oracles that give zero. -/
def zero : Oracles := ⟨0, 0, 0⟩
/-- A task name for one group, if the scene has one. -/
def task (c : Scene) : TaskName := epsilon fun τ => (c.size τ).val = 1
def z64 : Bytes := ofFn (0 : Dig)
variable (key) (ω : Table c.p lock) (rid : Rid c.p) (pk : Rho × Vec 6 Fq) (sg : Fin c.N → Run c.p → Option (Holder c))
/-- Helper `j` at the record `D`, with `P` pairs shown. -/
def ent (D : Desk c.p c.k) (P : ℕ) (j : Fin c.M) (own : List Fq) : Entry c :=
  ⟨j, rid.run, rid.task, rid.nonces, ⟨.running, z64, z64, D.V, D.cs, D.gs.map fun g i => g (.inl i) j, P⟩, own, [], rid.nonces j, task c⟩
/-- What stays through the batch: the key, the crate's parties, and the rest of the book. -/
structure Base (st : State c) : Prop where
  fine : Fine zero key calm ω st
  born : rid.run ∈ st.record.born
  keys : ∀ j ∉ c.Ch, ∃ o, helperKey GyreHelped.expand slots ω st.record j rid.run = some o ∧ (o.rho, o.t) = pk
  procs : ∀ j ∉ c.Ch, (st.code.procs (rid.nonces j)).isSome
  signers : ∀ i, (sg i rid.run).isSome → (st.code.signers i rid.run).isSome
  book : st.book.signers = sg ∧ st.book.labels = [] ∧ st.book.spoken = []
/-- Each honest helper's entry is `e`, with some points opened last. -/
def Stands (e : Fin c.M → List Fq → Entry c) (st : State c) : Prop :=
  Base key ω rid pk sg st ∧ ∀ j ∉ c.Ch, ∃ own, st.book.procs (rid.nonces j) = some (e j own)
/-- The round of helper `j` on `b` answers, and sets its entry alone. -/
def Sets (st : State c) (j : Fin c.M) (e' : List Fq → Entry c) (y : Except Abort Bytes × Hint c × Book c) : Prop :=
  y.1.isOk ∧ ∃ own l, y.2.2 = { st.book with procs := update st.book.procs (rid.nonces j) (some (e' own)), echoes := l }
variable {key ω rid pk sg}
theorem Base.next {st st' : State c} (h : Base key ω rid pk sg st) (f : Fine zero key calm ω st') (s : Stay st.code st'.code)
    (x : Extends st.record st'.record) (b : st'.book.signers = sg ∧ st'.book.labels = [] ∧ st'.book.spoken = []) : Base key ω rid pk sg st' :=
  ⟨f, x.born.subset h.born, fun j hj => let ⟨o, e, e'⟩ := h.keys j hj
    ⟨o, helperKey_stable _ _ _ x (fun y hy => (h.fine.1.reach.core.key y hy).counted) e, e'⟩,
    fun j hj => s.1 _ (h.procs j hj), fun i hi => s.2 _ _ (h.signers i hi), b⟩
/-- **A sweep**: each honest helper gets its message in turn. -/
theorem sweep (step : ∀ n b, Step zero key (.round n b)) (inj : ∀ i j, i ∉ c.Ch → j ∉ c.Ch → rid.nonces i = rid.nonces j → i = j)
    {e e' : Fin c.M → List Fq → Entry c} (Q : Rec c → Prop) (mono : ∀ s s', Extends s s' → Q s → Q s') (b : Fin c.M → Bytes)
    (small : ∀ j, Small (b j)) (h : ∀ j ∉ c.Ch, ∀ st own g, Base key ω rid pk sg st → Q st.record →
      st.book.procs (rid.nonces j) = some (e j own) →
      Does calm ω g (round zero key (rid.nonces j) (e j own) st.book (b j)) st.record fun y _ => Sets rid st j (e' j) y) :
    Leads zero key calm ω (fun st => Stands key ω rid pk sg e st ∧ Q st.record) (Stands key ω rid pk sg e') := by
  let I (m : ℕ) (st : State c) : Prop := Base key ω rid pk sg st ∧ Q st.record ∧
    ∀ j ∉ c.Ch, ∃ own, st.book.procs (rid.nonces j) = some (if j.val < m then e' j own else e j own)
  refine ((Leads.of_le fun st a => ⟨a.1.1, a.2, a.1.2⟩).trans (Leads.each (n := c.M) I fun i => ?_)).trans
    (.of_le fun st a => ⟨a.1, fun j hj => by simpa using a.2.2 j hj⟩)
  by_cases hi : i ∈ c.Ch
  · refine .of_le fun st a => ⟨a.1, a.2.1, fun j hj => ?_⟩
    have : j.val ≠ i.val := fun e => hj (Fin.ext e ▸ hi)
    simpa only [show j.val < i.val + 1 ↔ j.val < i.val by omega] using a.2.2 j hj
  refine Answers.leads <| Answers.one (step (rid.nonces i) (b i)) fun st g ⟨base, q, at'⟩ => ⟨base.fine, ?_⟩
  obtain ⟨own, ho⟩ := at' i hi
  rw [if_neg (lt_irrefl _)] at ho
  simp only [shim, toParty, ho, if_pos (small i)]
  refine (h i hi st own g base q ho).mono ?_
  rintro ⟨v, hint, k'⟩ s' ⟨ok, own', l, e1⟩
  refine ⟨ok, fun st' e2 e3 f s x _ => ⟨base.next f s (e3 ▸ x) (by rw [e2, e1]; exact base.book), mono _ _ (e3 ▸ x) q, fun j hj => ?_⟩⟩
  rw [e2, e1]
  by_cases e : j = i
  · subst e; exact ⟨own', by simp⟩
  · obtain ⟨o, ho⟩ := at' j hj
    have n1 : (rid.nonces j).val ≠ (rid.nonces i).val := fun n => e (inj j i hj hi (Fin.ext n))
    have n2 : j.val ≠ i.val := fun n => e (Fin.ext n)
    exact ⟨o, by simpa only [update_of_ne n1, show j.val < i.val + 1 ↔ j.val < i.val by omega] using ho⟩

/-! ## The parts of a round -/

/-- The last part of a round, as in `round`. -/
def send (key : Keys c) (n : ℕ) (e : Entry c) (k : Book c) (e' : Entry c) (coin : Option (Inp × Ext Fq)) :
    Moves c (Except Abort Bytes × Hint c × Book c) := do
  match ← speak zero key n e' with
  | .ok (v, e'', made) => pure (.ok v, .helper n e'' coin [], { k with
      procs := update k.procs n (some e''), echoes := if made then (e.j, e''.rid, e''.y.view) :: k.echoes else k.echoes })
  | .error a => pure (.error a, .helper n e coin [], { k with procs := update k.procs n (some { e with y := { e.y with stage := .failed } }) })
variable {g : F11} {s : Rec c} {n : ℕ} {e e' : Entry c} {k : Book c} {b : Bytes}
theorem does_round (run : e.y.stage = .running) {Ψ} (h : Does calm ω g (hear zero key n e k b) s fun y _ => y = .ok e')
    (h' : ∀ s', Does calm ω g (toss zero key n e' >>= fun x => send key n e k x.1 x.2) s' Ψ) : Does calm ω g (round zero key n e k b) s Ψ := by
  unfold round
  simp only [run]
  exact h.bind fun y s' hy => by subst hy; exact h' s'
theorem does_send {Ψ} {coin} (h : Does calm ω g (speak zero key n e') s fun y s' => ∃ v e'' made, y = .ok (v, e'', made) ∧
    ∀ l, Ψ (.ok v, .helper n e'' coin [], { k with procs := update k.procs n (some e''), echoes := l }) s') :
    Does calm ω g (send key n e k e' coin) s Ψ := h.bind fun y s' ⟨v, e'', made, hy, hΨ⟩ => by subst hy; exact hΨ _

/-- No value reached a helper from a holder. -/
def Clean (D : Desk c.p c.k) : Prop := ∀ x ∈ D.gs, ∀ i j, x (.inr i) j = []
theorem named_zero (e : Entry c) (t out) : e.named zero key t out = 0 := by
  funext a; rcases a with a | a
  · cases out <;> rfl
  · rfl
theorem stream_zero (r d t a b) : (own c).stream r d t a b = 0 := by
  unfold Own.stream; split_ifs
  · rfl
  · funext x; unfold Table.streams; split_ifs <;> rfl
theorem proc_eq {D : Desk c.p c.k} (h : Clean D) (P j own') :
    procOf zero key (ent rid D P j own') pk = (signCrew (L := lock) rid pk).proc (own c) D j := by
  unfold procOf Engine.Witness.Crew.proc
  congr 1
  · exact List.map_congr_left fun t _ => (named_zero _ _ _).trans (funext fun a => (stream_zero ..).symm)
  · rw [show (ent rid D P j own').y.got.length = D.gs.length from List.length_map _]
    exact List.map_congr_left fun t _ => (named_zero _ _ _).trans (funext fun a => (stream_zero ..).symm)
  · show (D.gs.map _).map _ = _
    rw [List.map_map]
    exact List.map_congr_left fun x hx => funext fun a => by rcases a with a | a; exacts [rfl, (h x hx a j).symm]
/-- The node on public values and each helper's node have the skeleton's shape. -/
theorem node_shape (D : Desk c.p c.k) (j) :
    (nodeOf GyreHelped.expand (own c) ω rid pk j D).map nil forget = (skel c rid.task).run D.V := by
  rw [← plan_skel j rid.task (GyreHelped.expand pk.1), Plan.run_map]; rfl
theorem blank_shape (D : Desk c.p c.k) (P j own') : ((ent rid D P j own').blank zero key).map nil forget = (skel c rid.task).run D.V :=
  blank_skel _
/-- The model's process of an honest helper stands at its node. -/
theorem Base.node {st : State c} (h : Base key ω rid pk sg st) {D : Desk c.p c.k} (hc : Clean D) {P j own'} (hj : j ∉ c.Ch)
    (e : st.book.procs (rid.nonces j) = some (ent rid D P j own')) :
    (∀ v f, nodeOf GyreHelped.expand (own c) ω rid pk j D = .list v f → own' = v.map (·.1)) ∧
    ((∃ f, nodeOf GyreHelped.expand (own c) ω rid pk j D = .echo f) → (j, Said.echo rid D.V) ∈ st.record.said) := by
  obtain ⟨m, o, -, h2, h3, -, h5, h6, -⟩ := h.fine.1.procs.ok _ _ e
  obtain ⟨o', e1, e2⟩ := h.keys j hj
  obtain rfl : o = o' := Option.some.inj (h2.symm.trans e1)
  have live := h5 (.inl rfl)
  subst e2
  have em := (live.eq h3).trans (proc_eq hc P j own')
  subst em
  rw [nodeOf, Engine.Witness.Own.tab_honest hj]
  exact ⟨live.own, h6.2 rfl⟩
end Refine.GyreHelpedBatch.Play.Witness
