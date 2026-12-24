import Gyre.Party.Many.Statement.Game
import Refine.Gyre.Proof.Played
/-! # Two machines whose calls agree give one game -/
noncomputable section
namespace Refine.Gyre.Many
open Classical Common
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Many
open Gyre.Engine (Setup)

/-- The calls of `M'` on the images of states and shares give the images of what the calls of `M` give, on the inputs of the game.
`I` and `J` are kept by the calls, each under a link seed and `I` under the identity of the join, and `U` holds of the identities. -/
structure Mirrors (p : Setup) (M M' : Many.Machine) (φ : M.σ → M'.σ) (ψ : M.Held → M'.Held) (I : Bytes → Identity → M.σ → Prop) (J : Bytes → M.Held → Prop)
    (U : Identity → Prop) : Prop where
  sharing : ∀ h, M'.sharing (ψ h) = M.sharing h
  log : ∀ x, M'.log (φ x) = M.log x
  ends : M'.ends = M.ends
  join : ∀ me c (job : Many.Job) wide i link (held : Option M.Held) fresh, let m := job.task c wide (held.map M.sharing)
    U me → me.fresh = [] → Formed p c → (∀ d ∈ m.target, Formed p d) → link.length = 64 → fresh.length = 64 → (∀ h ∈ held, J link h) →
    M'.join me m i link (held.map ψ) fresh = (M.join me m i link held fresh).map (fun y => (φ y.1, y.2)) ∧ ∀ y ∈ M.join me m i link held fresh, I link me y.1
  step : ∀ {L} x me b, I L me x → U me → me.fresh = [] → b.length < 2 ^ 62 → M'.step (φ x) me b = ((M.step x me b).1, φ (M.step x me b).2) ∧ I L me (M.step x me b).2
  approve : ∀ {L me} x ctx m, I L me x → ctx.length + m.length < 2 ^ 62 → M'.approve (φ x) ctx m = φ (M.approve x ctx m) ∧ I L me (M.approve x ctx m)
  take : ∀ {L me} x held, I L me x → (∀ h ∈ held, J L h) → M'.take (φ x) (held.map ψ) = ((M.take x held).1.map fun a => (ψ a.1, a.2), φ (M.take x held).2) ∧
    I L me (M.take x held).2 ∧ ∀ a ∈ (M.take x held).1, J L a.1
  receive : ∀ me c (old : Sharing) next n wide i link held b, let m := (Many.Job.reshare old.name next n).task c wide (some old)
    U me → me.fresh.length = 64 → Formed p c → Formed p next → M.ends old.rho → link.length = 64 → b.length < 2 ^ 62 → (∀ h ∈ held, J link h) →
    M'.receive me m i link (held.map ψ) b = (M.receive me m i link held b).map (fun a => (ψ a.1, a.2)) ∧ ∀ a, M.receive me m i link held b = .ok a → J link a.1

section Shadow
variable {p : Setup} {σ σ' Held Held' : Type} (φ : σ → σ') (ψ : Held → Held')
def entry (h : Many.Entry p Held) : Many.Entry p Held' := ⟨h.party, h.slot, ψ h.held, h.record, h.root, h.fit⟩
def proc (x : Proc p σ) : Proc p σ' := ⟨x.party, x.slot, x.record, x.job, φ x.member⟩
/-- The image of a state of the game. -/
def shadow (s : Many.State p σ Held) : Many.State p σ' Held' :=
  ⟨s.seeds, s.procs.map (proc φ), s.disk.map (entry ψ), s.gone, s.approved, s.leaving⟩
/-- The link seed in each place. -/
def seedAt {n : ℕ} (links : Fin n → Party.Seed) (a : ℕ) : Bytes := List.ofFn (Circuit.nth links a)
def Kept (lk : ℕ → Bytes) (ik : Fin p.N → Identity) (I : Bytes → Identity → σ → Prop) (J : Bytes → Held → Prop) (s : Many.State p σ Held) : Prop :=
  (∀ x ∈ s.procs, I (lk x.slot) (ik x.party) x.member) ∧ ∀ h ∈ s.disk, J (lk h.slot) h.held
variable {ψ} {sh : Held → Sharing} {sh' : Held' → Sharing} (s : Many.State p σ Held)
theorem shadow_held (a : ℕ) : (shadow φ ψ s).held a = (s.held a).map (entry ψ) := by
  simp only [shadow, Many.State.held, List.zipIdx_map, List.find?_map, Option.map_map]; rfl
theorem shadow_stored (e : ∀ h, sh' (ψ h) = sh h) (j : Fin p.N) (n : Bytes) :
    (shadow φ ψ s).stored sh' j n = (s.stored sh j n).map fun h => (entry ψ h.1, h.2) := by
  simp only [shadow, Many.State.stored, List.zipIdx_map, List.find?_map, ← e]; rfl
theorem shadow_had (e : ∀ h, sh' (ψ h) = sh h) (j : Fin p.N) (n : Bytes) : (shadow φ ψ s).had sh' j n = s.had sh j n := by
  simp only [shadow, Many.State.had, List.mem_map, exists_exists_and_eq_and, entry, e]
theorem shadow_find (e : ∀ h, sh' (ψ h) = sh h) (P : Sharing → Bool) :
    (shadow φ ψ s).disk.find? (fun h => P (sh' h.held)) = (s.disk.find? fun h => P (sh h.held)).map (entry ψ) := by
  simp only [shadow, List.find?_map, ← e]; rfl
theorem shadow_open (e : ∀ h, sh' (ψ h) = sh h) {log : σ → List (Bytes × Bytes × ℕ)} {log' : σ' → List (Bytes × Bytes × ℕ)} (e' : ∀ x, log' (φ x) = log x)
    (κ ids O NG N h m) : (shadow φ ψ s).Open κ ids O sh' log' NG N (entry ψ h) m = s.Open κ ids O sh log NG N h m := by
  have o : (shadow φ ψ s).opened log' = s.opened log := by simp only [Many.State.opened, shadow, List.flatMap_map, proc, e']
  have x (r : Bytes) : (shadow φ ψ s).Excused κ ids O sh' r m = s.Excused κ ids O sh r m := by
    simp only [shadow, Many.State.Excused, List.mem_map, exists_exists_and_eq_and, entry, e]
  have b (r : Bytes) : (shadow φ ψ s).Broken log' r = s.Broken log r := by
    simp only [shadow, Many.State.Broken, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, exists_exists_and_eq_and, proc, e']
  simp only [Many.State.Open, Many.State.born, o, x, b]; rfl
variable {s} {lk : ℕ → Bytes} {ik : Fin p.N → Identity} {I : Bytes → Identity → σ → Prop} {J : Bytes → Held → Prop}
theorem Kept.held (h : Kept lk ik I J s) (a : ℕ) : ∀ y ∈ (s.held a).map (·.held), J (lk a) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  have at' : z.1.slot = a := have := List.find?_some hz; (of_decide_eq_true this).1
  exact at' ▸ h.2 _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hz))
theorem Kept.set (h : Kept lk ik I J s) (n : ℕ) {x : Proc p σ} (hx : I (lk x.slot) (ik x.party) x.member) :
    ∀ y ∈ s.procs.set n x, I (lk y.slot) (ik y.party) y.member := fun y hy => by
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  exacts [h.1 y hy, hx]
end Shadow

theorem answer_onto {p : Setup} (κ : Fixed) (K : ℕ) (ids : Fin p.N → Party.Seed) (g : Table) {M M' : Many.Machine} {φ ψ I J U} (S : Mirrors p M M' φ ψ I J U)
    (hU : ∀ j v, U (Many.identity κ ids j v)) (links : Fin K → Party.Seed) (wide : Bool) (x : Many.Move p) (s : Many.State p M.σ M.Held) 
    (hs : Kept (seedAt links) (Many.identity κ ids · []) I J s) :
    Onto (Kept (seedAt links) (Many.identity κ ids · []) I J) (shadow φ ψ) (Many.answer κ K ids g M' links wide x (shadow φ ψ s)) (Many.answer κ K ids g M links wide x s) := by
  have seeds : (shadow φ ψ s).seeds = s.seeds := rfl
  have slot (j u) : (shadow φ ψ s).slot j u = s.slot j u := rfl
  have procs (n : ℕ) : (shadow φ ψ s).procs[n]? = (s.procs[n]?).map (proc φ) := List.getElem?_map ..
  have held (a : ℕ) : ((shadow φ ψ s).held a).map (·.held) = ((s.held a).map (·.held)).map ψ := by
    rw [shadow_held, Option.map_map, Option.map_map]; rfl
  have stored := shadow_stored φ s S.sharing
  have had := shadow_had φ s S.sharing
  cases x with
  | hash x => exact onto_pure rfl hs
  | link j c old =>
    simp only [Many.answer, seeds, slot]
    split
    · exact onto_draw _ fun v => ⟨rfl, hs⟩
    · exact onto_pure rfl hs
  | join j c job =>
    simp only [Many.answer, slot, show (shadow φ ψ s).procs.length = s.procs.length from List.length_map _]
    cases s.slot j (c.purpose (oracles κ g)) with
    | none => exact onto_pure rfl hs
    | some a =>
    have e1 := held a
    have e2 : ((shadow φ ψ s).held a).map (M'.sharing ·.held) = ((s.held a).map (·.held)).map M.sharing := by
      simp only [shadow_held, Option.map_map, Function.comp_def, entry, S.sharing]
    have e3 : ((shadow φ ψ s).held a).map (fun h => (M'.sharing h.held).name) = (s.held a).map fun h => (M.sharing h.held).name := by
      simp only [shadow_held, Option.map_map, Function.comp_def, entry, S.sharing]
    have e4 : (s.held a).map (M.sharing ·.held) = ((s.held a).map (·.held)).map M.sharing := (Option.map_map ..).symm
    simp only [Option.elim_some, e1, e2, e3, e4]
    split
    swap
    · exact onto_pure rfl hs
    rename_i hc
    refine onto_draw _ fun v => ?_
    obtain ⟨e, hr⟩ := S.join (Many.identity κ ids j []) c job wide (place κ ids j c) (List.ofFn (Circuit.nth links a)) _ (List.ofFn v) (hU _ _) rfl
      (by tauto) (by tauto) List.length_ofFn List.length_ofFn (hs.held a)
    rw [e]
    generalize M.join _ _ _ _ _ _ = q at hr ⊢
    cases q with
    | none => exact ⟨rfl, hs⟩
    | some y =>
      refine ⟨?_, fun z hz => ?_, hs.2⟩
      · simp only [Option.map_some, Option.elim_some, shadow_held]
        cases s.held a <;> simp [shadow, entry, proc]
      · rcases List.mem_append.1 hz with hz | hz
        · exact hs.1 z hz
        · obtain rfl := List.mem_singleton.1 hz
          exact hr y rfl
  | deliver n b =>
    simp only [Many.answer, procs]
    split
    · exact onto_pure rfl hs
    rename_i hb
    cases hx : s.procs[n]? with
    | none => exact onto_pure rfl hs
    | some x =>
    obtain ⟨e1, r1⟩ := S.step x.member (Many.identity κ ids x.party []) b (hs.1 x (List.mem_of_getElem? hx)) (hU _ _) rfl (by omega)
    obtain ⟨e2, r2, -⟩ := S.take _ _ r1 (hs.held x.slot)
    obtain ⟨e3, -, r3⟩ := S.take _ none r1 nofun
    simp only [Option.map_some, Option.elim_some, proc, held, e1, e2, show M'.take _ none = _ from e3, had]
    generalize M.take _ (Option.map _ _) = z at r2 ⊢
    generalize M.take _ none = w at r3 ⊢
    refine onto_pure ?_ ⟨hs.set n r2, fun y hy => ?_⟩
    · obtain ⟨_ | z, z'⟩ := z
      · obtain ⟨_ | w, w'⟩ := w <;> simp [shadow, entry, proc, List.map_set, S.sharing]
      · by_cases hh : s.had M.sharing x.party (M.sharing z.1).name <;> obtain ⟨_ | w, w'⟩ := w <;>
          simp [shadow, entry, proc, List.map_set, S.sharing, Option.filter, hh]
    · rcases List.mem_append.1 hy with hy | hy
      · exact hs.2 y hy
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        exact r3 a (Option.mem_toList.1 ha)
  | approve n ctx m =>
    simp only [Many.answer, procs]
    split
    · exact onto_pure rfl hs
    rename_i hb
    rcases hx : s.procs[n]? with _ | ⟨j, a, c, _ | ⟨nm, B, w⟩ | _, x⟩
    iterate 2 exact onto_pure rfl hs
    swap
    · exact onto_pure rfl hs
    obtain ⟨e1, r1⟩ := S.approve x ctx m (hs.1 _ (List.mem_of_getElem? hx)) (not_le.1 hb)
    simp only [Option.map_some, Option.elim_some, proc, stored, e1]
    cases s.stored M.sharing j nm with
    | none => exact onto_pure rfl hs
    | some h => exact onto_pure (by simp only [Option.map_some, Option.elim_some, shadow, entry, S.sharing, List.map_set]; rfl) ⟨hs.set n r1, hs.2⟩
  | endorse j r k m =>
    simp only [Many.answer, S.ends]
    split
    · exact onto_pure rfl hs
    · exact onto_draw _ fun v => ⟨rfl, hs⟩
  | receive j c old next b n =>
    simp only [Many.answer, slot, had, S.ends]
    cases s.slot j (next.purpose (oracles κ g)) with
    | none => exact onto_pure rfl hs
    | some a =>
    simp only [Option.elim_some, held, shadow_find φ s S.sharing (· = old)]
    split
    swap
    · exact onto_pure rfl hs
    rename_i hc
    refine onto_draw _ fun v => ?_
    obtain ⟨e, hr⟩ := S.receive (Many.identity κ ids j (List.ofFn v)) c old next n wide (place κ ids j next) (List.ofFn (Circuit.nth links a)) _ b (hU _ _)
      List.length_ofFn (by tauto) (by tauto) (by tauto) List.length_ofFn (by tauto) (hs.held a)
    rw [e]
    generalize M.receive _ _ _ _ _ _ = q at hr ⊢
    cases q with
    | error _ => exact ⟨rfl, hs⟩
    | ok y =>
      refine ⟨?_, hs.1, fun z hz => ?_⟩
      · cases List.find? _ s.disk <;> simp [Except.map, shadow, entry]
      · rcases List.mem_append.1 hz with hz | hz
        · exact hs.2 z hz
        · obtain rfl := List.mem_singleton.1 hz
          exact hr y rfl
  | erase j nm =>
    simp only [Many.answer, stored]
    cases s.stored M.sharing j nm with
    | none => exact onto_pure rfl hs
    | some h => exact onto_pure rfl hs
/-- Two machines give one game if under each table the calls of one mirror those of the other. -/
theorem game_eq (p : Setup) (κ : Fixed) (K : ℕ) (M M' : Table → Many.Machine) (wide H E NG N 𝒜) (U : Identity → Prop)
    (hU : ∀ (ids : Fin p.N → Party.Seed) j v, U (Many.identity κ ids j v)) (S : ∀ g, ∃ φ ψ I J, Mirrors p (M g) (M' g) φ ψ I J U) :
    Many.game p κ K M wide H E NG N 𝒜 = Many.game p κ K M' wide H E NG N 𝒜 := by
  unfold Many.game
  generalize unif Party.Table = d
  refine congrArg Env.closed.Pr (bind_same _ fun g => bind_same _ fun ids => bind_same _ fun links => ?_)
  obtain ⟨φ, ψ, I, J, S⟩ := S g
  refine bind_onto (serve_onto _ _ (answer_onto κ K ids g S (hU ids) links wide) _ ⟨[], [], [], [], [], []⟩ ⟨nofun, nofun⟩) fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
  dsimp only
  rw [shadow_find φ s S.sharing (·.name = nm)]
  cases List.find? _ s.disk with
  | none => rfl
  | some h => simp only [Option.map_some, shadow_open φ s S.sharing S.log]; simp only [entry, S.sharing]
end Refine.Gyre.Many
