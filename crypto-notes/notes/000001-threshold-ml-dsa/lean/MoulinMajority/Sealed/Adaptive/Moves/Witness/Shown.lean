import MoulinMajority.Sealed.Adaptive.Moves.Witness.ShownDry
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Run
/-! # A KEM that shows its secrets gives the key with no fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {S : Party G × Party G → Dig} {h x : Party G → Dig} {g : (z : Ora) → z.Ans} {A : Table G} {key : KeyInfo} {c : ℕ → Vals}

theorem runs_keys {z : Both T K G} : runs o (each G.n fun j => (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes)) z = (z.w.shared, z) := runs_each o fun j => by
  obtain ⟨d, w⟩ := z
  unfold runs
  rw [show Prog.serve (acting T K) (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes) d = .ask (.ideal none j) fun y => .ret (y.getD [], d) from rfl, ran_ask, Model.answer, if_pos (by simp)]
  rfl
attribute [local irreducible] later in
/-- The made-up members store the shares of the true ones. -/
theorem dry_shares (hG : Ready G) (ev : T.Even K) (sh : Shows K) (home : key.committee = 0)
    (co : ∀ A', Alike A A' → ∃ b P, Course (born G) 0 g A' 0 key (fun j => curve (G.f 0) c (G.point j)) b P) (ch : Chosen T K o h x g A) (ap : Apart T K o x)
    (un : Unfailing K (born G) o h x (partsOne T K o x)) {y} (hy : y = partsOne T K o x) {m : Party G → Said G × Machine G}
    (e : ∀ i, m i = (firstWords T K o h x (born G) y (fun _ => blank K x) [] i, if i ∈ everyone (born G) then (started K o i h x (born G) y (blank K x),
      { procs := update (fun _ => none) 0 (some (seatZero T K o i h x (born G) y (blank K x) 0 ⟨fun _ => none, ∅⟩)) }) else (blank K x, {}))) :
    ∃ name, ∀ i, ((eval o ((later T K y (0, fun i => (m i).1) 27).serve (dry T K (keysOf K x)) fun i => (m i).2)).2 i).2.named = namedOne T K o h x key c name i := by
  subst hy
  obtain ⟨A', mac, mark, al, hr⟩ := hears_blank hG sh ch un
  obtain ⟨b, P, co⟩ := co A' al
  have C : Scene T K o h x (born G) (partsOne T K o x) 0 g A' 0 (fun j => curve (G.f 0) c (G.point j)) key b P mac mark [] (fun _ => blank K x) (fun _ => ⟨fun _ => none, ∅⟩) fun _ => [] :=
    ⟨hG, ev, ap, .one, co, ch.1, hr, (ch.2.1 _).symm, fun _ => rfl, fun _ => rfl, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  let w : Board T K G := ⟨⟨([], ()), (List.finRange G.n).map .corrupt⟩, fun _ => (blank K x, {}), keysOf K x⟩
  have all (i) : w.log.Corrupt i := List.mem_map_of_mem (List.mem_finRange i)
  have none' {i run c y l} : .step i run c y l ∉ w.log.events := fun u => by obtain ⟨_, -, e⟩ := List.mem_map.1 u; cases e
  have none'' {i run c y l} : .step i run c y l ∉ (asRead w).log.events := fun u => let ⟨_, u, _⟩ := read_step.1 u; none' u
  obtain ⟨r, z, name, a, s, -⟩ := later_run (M := fun t r => t = born G ∧ r = 0) (z₀ := ⟨fun i => some (m i).2, w⟩) (r₀ := (0, fun i => (m i).1)) (name₀ := []) C ⟨rfl, rfl⟩
    ⟨⟨fun i => ⟨fun _ => rfl, fun _ => all i⟩, fun i => by show (m i).2.2.armed = []; rw [e]; split_ifs <;> rfl, fun _ _ ⟨_, _, _, _, _, _, u, _⟩ => (none'' u).elim,
        fun i r => by
          rw [show ages (asRead w).log i r = [] from List.filterMap_eq_nil_iff.2 fun v u => by rcases v with _ | _; exacts [(none'' u).elim, rfl]]; exact ⟨.nil, nofun⟩,
        fun _ _ _ _ _ => none', fun i u => (u (all i)).elim, fun _ _ _ _ _ u => (none' u).elim, fun l _ _ _ _ _ _ u => (none'' (u ▸ List.mem_append_right _ List.mem_cons_self)).elim⟩,
      fun i => by
        show (m i).2.1 = _ ∧ ∀ q, 0 < q → (m i).2.2.procs q = none
        rw [e]; simp only [le_refl, true_and]; split_ifs
        exacts [⟨rfl, fun q u => by simp only [update_of_ne u.ne']⟩, ⟨rfl, fun _ _ => rfl⟩],
      fun i => by show (m i).2.2.named = _; rw [e, if_neg (c := lastOf (born G) < 1 ∧ _) fun u => absurd u.1 (show ¬ 27 < 1 by decide)]; split_ifs <;> rfl,
      nofun, fun _ => ⟨funext fun i => congrArg Prod.fst (e i), fun i u => by show (m i).2.2.procs 0 = _; rw [e, if_pos u]; rfl⟩, nofun, nofun,
      fun _ _ u => absurd u (notMem_empty _), nofun, nofun⟩ 27 (by omega)
  rw [dry_runs all rfl] at a
  exact ⟨name, fun i => ((congrArg (fun z : Both T K G => (z.held i).2.named) (Prod.mk.inj a).2).trans (s.named i)).trans (by rw [home]; exact ite_congr (by simp [tag_born, lastOf]) (fun _ => rfl) fun _ => rfl)⟩
attribute [local irreducible] later mimic in
theorem kemShown : KemShown := by
  refine ⟨fun _ _ _ => rfl, fun G hG g s B hs hb => ?_⟩
  obtain ⟨A, key, c, near, home, fin, zero, co⟩ := key_near hG g hs hb B
  refine ⟨A, key, near, fun T K ev sh o S h x ch ap un => ?_⟩
  obtain ⟨A', mac, mark, al, hr⟩ := hears_born (S := S) hG ev ch un
  obtain ⟨b, P, co'⟩ := co A' al
  have C : Scene T K o h x (born G) (partsOne T K o x) 0 g A' 0 (fun j => curve (G.f 0) c (G.point j)) key b P mac mark [] (fun i => storeZero K i S h x) (fun _ => ⟨fun _ => none, ∅⟩) fun _ => [] :=
    ⟨hG, ev, ap, .one, co', ch.1, fun i m => by have := hr i (all_born ▸ m); rwa [storeOne, if_pos (all_born ▸ m)] at this, (ch.2.1 _).symm, fun _ => rfl, fun _ => rfl, nofun,
      fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨⟨th, w⟩, z₁, a₁, cm, s₁⟩ := Stage.start (p := 0) (M := fun t r => t = born G ∧ r = 0) (z := ⟨fun _ => none, opening T K S h x⟩) (name' := []) (r := (0, fun _ => {})) C (fun _ => rfl)
    ⟨tidy_opening, fun i => ⟨rfl, fun _ _ => rfl⟩, fun i => rfl, fun _ => ⟨fun _ => rfl, nofun⟩, nofun, nofun, nofun, nofun, nofun, nofun⟩
  obtain rfl : w = _ := (s₁.one rfl).1
  obtain ⟨r, z, name, a₂, st, f⟩ := later_run C ⟨rfl, rfl⟩ s₁ 28 le_rfl
  have up (i) : ¬ z.w.log.Corrupt i := fun u => nomatch (cm.2.2 i).1.1 ((f i).1 u)
  have fl : fallen z.w = ∅ := eq_empty_of_forall_notMem fun i u => up i (mem_fallen.1 u)
  have held (i) : (z.held i).1 = storeOne T K o i S h x := (st.store i).1.trans (ite_congr (by simp [all_born]) (fun _ => rfl) fun _ => rfl)
  have named (i) : (z.held i).2.named = namedOne T K o h x key c name i := (st.named i).trans (by rw [home]; exact ite_congr (by simp [tag_born, lastOf]) (fun _ => rfl) fun _ => rfl)
  obtain ⟨j, mj⟩ := hG.2.1
  have wi : Within key z.w := st.tidy.within hG (k₀ := key) (r₀ := 0) (name := name) (fl ▸ fun _ => by simp) (fun _ _ => .inl) (fun i r m => by
      rw [named, namedOne] at m; split_ifs at m
      exacts [by rw [List.mem_singleton.1 m, home]; exact zero_le_one, nomatch m])
    (fun i => made_once (T := T) (K := K) (o := o) (i := i) (S := S) (h := h) (x := x) (y := []) (key := key) hG home _ (by rw [st.tidy.taken.stands (up i), held]; simp))
    (st.tidy.stored j (up j) _ (by rw [named, namedOne, if_pos mj]; exact List.mem_singleton_self _))
  obtain ⟨name', e⟩ := dry_shares hG ev sh home co ch ap un rfl (mimic_at (st := fun i => storeZero K i S h x) hG ev ap sh un)
  refine ⟨z.w, mem_of_ran o (ran_of_runs ?_ st.tidy.taken up), fl, wi.2.2.1, congrArg PMF.pure (eq_true ⟨⟨wi.2.2.2.1, ch.1 _ ▸ fin⟩, wi.1, wi.2.1⟩)⟩
  unfold spying
  rw [runs_then o runs_keys, runs_then o (runs_cohort (x := x) rfl 0), runs_then o a₁, runs_then o a₂, runs_then o (runs_look ..), runs_then o (runs_look ..), eval_each, eval_map, runs_pure]
  suffices ∀ d : Party G → Machine G, (∀ i, (d i).2.named = namedOne T K o h x key c name' i) →
      (Guess.key (((List.finRange G.n).findSome? fun i => (d i).2.records.head?.map (·.1)).getD ⟨0, 0, 0, 0, 0⟩)
        (both fun k => (MoulinMajority.through G.point (G.members 0) (fun i => (d i).2.records.head?.elim 0 (·.2.1)) 0 k).1.valMinAbs) : Guess G) = .key key s from congrArg (·, z) (this _ e)
  intro d e
  have rc (i) : (d i).2.records = (namedOne T K o h x key c name' i).map (·.2) := congrArg _ (e i)
  refine congrArg₂ Guess.key ?_ (whole_back hG hs zero fun i m => by rw [rc, namedOne, if_pos m]; rfl)
  cases u : (List.finRange G.n).findSome? fun i => (d i).2.records.head?.map (·.1) with
  | none => have := List.findSome?_eq_none_iff.1 u j (List.mem_finRange j); rw [rc, namedOne, if_pos mj] at this; cases this
  | some k => obtain ⟨i, -, v⟩ := List.exists_of_findSome?_eq_some u; rw [rc, namedOne] at v; split_ifs at v <;> cases v; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
