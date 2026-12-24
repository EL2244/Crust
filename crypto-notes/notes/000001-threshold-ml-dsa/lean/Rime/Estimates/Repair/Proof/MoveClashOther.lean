import Rime.Estimates.Repair.Proof.MoveClashCheck
import Rime.Estimates.Repair.Proof.MoveClashChecked
import Rime.Estimates.Repair.Proof.MoveClashKeep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

abbrev gidP (h : Home G) (w : Abroad G) (st : Still.State T) : Prog (Z3 T) (V3 T) (Option Dig × Still.State T) :=
  (text h w.gid : Mid T _).serve down st
def GidFact (g : Tab3 T) (h : Home G) (w : Abroad G) (st : Still.State T) : Prop :=
  NoDraw (gidP h w st) ∧ (Hop.eval g (gidP h w st)).2 = st ∧ ∀ z V pub, w = .foreign z V pub →
    (Hop.eval g (gidP h w st)).1 = some (val g (.group (rootVal g z) V pub)) ∧ pt (rootPt z) ∈ asked g (gidP h w st) ∧
    pt (.group (rootVal g z) V pub) ∈ asked g (gidP h w st)
theorem Inv.withFar {g : Tab3 T} {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    {l : List (Description G)} (hl : ∀ p' ∈ l, o.params ≠ some p') {far : List Dig}
    (hf : ∀ gid ∈ far, gid ∈ o.far ∨ ∃ z : Root G, ∃ V pub, gid = val g (.group (rootVal g z) V pub) ∧
      pt (rootPt z) ∈ L.map (·.1) ∧ pt (.group (rootVal g z) V pub) ∈ L.map (·.1) ∧ ∀ p', z = .inl p' → p' ∈ l)
    (st' : Still.State T) : Inv g (({ o with away := l ++ o.away, far := far }, st'), L) := by
  refine ⟨i.vals, i.none, i.near, fun gid hg => ?_, fun p' hp' => ?_, i.lost⟩
  · rcases hf gid hg with h | ⟨z, V, pub, e, m1, m2, m3⟩
    · obtain ⟨z, V, pub, e, m1, m2, m3⟩ := i.far gid h
      exact ⟨z, V, pub, e, m1, m2, fun p' e' => List.mem_append_right _ (m3 p' e')⟩
    · exact ⟨z, V, pub, e, m1, m2, fun p' e' => List.mem_append_left _ (m3 p' e')⟩
  · rcases List.mem_append.1 hp' with h | h
    · exact hl p' h
    · exact i.away p' h
theorem ends_wrap_ite {α : Type} {g : Tab3 T} {c : Prop} [Decidable c] {p q : Mid T (α × Over G)} {st : Still.State T}
    {L : Seen (V3 T)} {P : α × St' T → Prop} (hp : c → Ends g (wrap p st L) P) (hq : ¬ c → Ends g (wrap q st L) P) :
    Ends g (wrap (if c then p else q) st L) P := by
  split_ifs with h
  · exact hp h
  · exact hq h
theorem other_inv (g : Tab3 T) {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    (h : Home G) (w : Abroad G) (x : Work G) (hc : GidFact g h w st) :
    Ends g (wrap (act 1 (.other h w x) o) st L) (fun r => Inv g r.2) := by
  unfold act
  dsimp only
  refine ends_wrap_ite (fun hcnd => ?_) (fun _ => ?_)
  · rw [wrap_bind]
    intro res hres
    rw [fixed_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨a, ha, hres⟩ := hres
    obtain ⟨nd, est, hw⟩ := hc
    change a ∈ (fixed g ((gidP h w st).serve (logger watch) L)).support at ha
    rw [logged_eval g watch nd, PMF.mem_support_pure_iff] at ha
    subst ha
    have vN := vals_log g ((asked g (gidP h w st)).filter watch)
    have vNL : Vals g (((asked g (gidP h w st)).filter watch).map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z)) ++ L) :=
      fun e he => (List.mem_append.1 he).elim (vN e) (i.vals e)
    have sub {z : Z3 T} (hz : z ∈ L.map (·.1)) :
        z ∈ ((((asked g (gidP h w st)).filter watch).map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z))) ++ L).map (·.1) := by
      rw [List.map_append]; exact List.mem_append_right _ hz
    have i0 := i.grow (o' := o) (st' := st) (keep5_refl o) vN
    rcases hE : Hop.eval g (gidP h w st) with ⟨ores, st1⟩
    rw [hE] at est hw hres
    simp only at est hres
    subst est
    cases w with
    | corrupt gid0 =>
      simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte] at hres
      have i1 := i0.withFar (l := (Abroad.corrupt gid0).params.toList) (far := o.far) (fun p' h' => by simp [Abroad.params] at h')
        (fun gid hg => .inl hg) st1
      exact ends_wrap (Q := Keep5 _) (keep_labour _ _ _ _) (fun o' st' new q v => i1.grow q v) res hres
    | foreign z V pub =>
      obtain ⟨egid, m1, m2⟩ := hw z V pub rfl
      simp only at egid
      subst egid
      simp only [Option.getD_some, ↓reduceIte] at hres
      by_cases hn : val g (.group (rootVal g z) V pub) ∈ o.near.map (·.1)
      · rw [if_pos ⟨le_rfl, trivial, hn⟩] at hres
        have e' : res = (none, ({ o with lost := true }, st1), _) := (PMF.mem_support_pure_iff ..).1 hres
        subst e'
        refine i.withLost vN ?_
        obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hn
        obtain ⟨p0, V0, hp0, e0, k1, k2, k3⟩ := i.near y hy
        have hz : z ≠ .inl p0 := fun ez => hcnd.2.2.1 p0 (by rw [ez]; rfl) hp0
        exact clash_far vNL (sub k1) (sub k3) (mem_log g (watch_root z) m1 L) (mem_log g rfl m2 L) hz (e0.symm.trans hy1)
      · rw [if_neg (fun h => hn h.2.2)] at hres
        have i1 := i0.withFar (l := (Abroad.foreign z V pub).params.toList)
          (far := val g (.group (rootVal g z) V pub) :: o.far)
          (fun p' h' => hcnd.2.2.1 p' (Option.mem_toList.1 h'))
          (fun g' hg => (List.mem_cons.1 hg).elim (fun e => .inr ⟨z, V, pub, e, mem_log g (watch_root z) m1 L, mem_log g rfl m2 L,
            fun p' ez => by subst ez; exact Option.mem_toList.2 rfl⟩) .inl) st1
        exact ends_wrap (Q := Keep5 _) (keep_labour _ _ _ _) (fun o' st' new q v => i1.grow q v) res hres
  · intro res hres
    have e : res = (none, (o, st), L) := (PMF.mem_support_pure_iff ..).1 hres
    subst e; exact i
end Rime.Estimates.Repair.Moves.Clash
