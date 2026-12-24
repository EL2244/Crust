import Ogive.Proof.Three.CoreListRel
import Ogive.Proof.Three.CoreBlocksToss
import Ogive.Proof.Three.CoreBlocksEasy
import Ogive.Proof.Three.Base
/-! # List, and the opening of a list -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {A : Mat} {w : Written Γ} {T : Lazy Γ}

def shifted (coin : Fin 3 → Key) (d : Hash) (us : List Shift) : Entries Γ := us.mapIdx fun k u => ⟨.shift coin d k, u⟩
theorem mem_shifted {coin d us y} (h : y ∈ shifted (Γ := Γ) coin d us) : ∃ k u, us[k]? = some u ∧ y = ⟨.shift coin d k, u⟩ := by
  obtain ⟨k, lt, rfl⟩ := List.mem_mapIdx.1 h; exact ⟨k, _, List.getElem?_eq_getElem lt, rfl⟩
theorem eval_leaves {Z α : Type} {V : Z → Type} (G : (z : Z) → V z) {p : Prog Z V α} {Q : α → Prop} (h : Leaves Q p) : Q (eval G p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem view_shifted {coin d us} {n : ℕ} {u} (h : us[n]? = some u) : view g (put w (shifted coin d us)) (pt (.shift coin d n)) = u := by
  have : put w (shifted (Γ := Γ) coin d us) (.shift coin d n) = some u := by
    refine put_on (List.mem_mapIdx.2 ⟨n, (List.getElem?_eq_some_iff.1 h).1, by rw [(List.getElem?_eq_some_iff.1 h).2]⟩) fun b m => ?_
    obtain ⟨k, u', a, e⟩ := mem_shifted m
    cases e; exact Option.some.inj (a.symm.trans h)
  rw [← view_overt g _ (z := pt (.shift coin d n)) trivial]
  simp only [seenPub, pub, this]; rfl
theorem le_opening {pid S d} (L : ℕ) (new : ∀ k, T (.shf pid S d k) = none) : Le (lsem g A (sec (.opening pid S d L)) w T) (each L fun _ => Γ.D.shift) fun y us =>
    y.1.2 = put w (shifted (eval (view g w) (each 3 (halves pid S d))) d (List.ofFn us)) ∧ Off (fun c => ∃ pid S k, c = .shf pid S d k) T y.2 ∧
    ∀ k : Fin L, y.2 (.shf pid S d k) = some (us k) := by
  have q : Only Quiet (each 3 (halves pid S d) : Three.Code Γ _) := only_each fun _ => only_halves fun _ => ⟨trivial, fun _ => trivial⟩
  rw [lsem_sec]
  simp only [serveSec, writes, reduceCtorEq, if_false, lz_map, lz_bind, lz_low g A w T q, PMF.pure_bind, gather, lz_each, PMF.map_comp]
  generalize eval (view g w) (each 3 (halves pid S d)) = coin
  refine Le.mapLeft ((le_each _ _ _ (fun k : Fin L => (· = .shf pid S d k)) (fun _ => True)
    (fun k (a : Entries Γ) (u : Shift) T => a = [⟨.shift coin d k, u⟩] ∧ T (.shf pid S d k) = some u) (fun k k' z a b => Fin.ext (by have := a.symm.trans b; simpa using this))
    (fun _ _ _ _ => trivial) (fun k a b T T' h e => ⟨h.1, (e _ rfl).trans h.2⟩) (fun k T' _ n => ?_) T trivial fun k z e => e ▸ new k).mono fun y us ⟨o, h⟩ =>
      ⟨?_, o.trans (Off.refl (fun _ => False) _) (fun z ⟨k, e⟩ => ⟨_, _, _, e⟩) fun _ => False.elim, fun k => (h k).2⟩)
  · show Le (lz g (cell (.shf pid S d k) >>= fun u => pure _) T') _ _
    rw [lz_bind, lz_cell g T' (z := .shf pid S d k) trivial, ← PMF.bind_pure Γ.D.shift]
    refine (le_cell _ (n _ rfl)).bind fun y b ⟨e, _⟩ => ?_
    subst e; exact Le.pure ⟨Off.update (S := (· = .shf pid S d k)) T' rfl _, rfl, update_self (Cell.shf pid S d k) (some b) T'⟩
  · refine congrArg (put w) ?_
    show (List.ofFn y.1).flatten = _
    rw [show y.1 = _ from funext fun k => (h k).1]
    refine List.ext_getElem (by simp [shifted, List.length_flatten, Function.comp_def]) fun n a b => ?_
    have : (List.ofFn fun k : Fin L => [(⟨.shift coin d k, us k⟩ : (x : Point .three Γ) × x.Ans)]).flatten = List.ofFn fun k : Fin L => ⟨.shift coin d k, us k⟩ := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.flatMap_def, List.map_eq_flatMap]
    simp [this, shifted]
theorem tie_list (i : Γ.Party) (r : Ask .three Γ) (places : List Attempt) : Tie (.list i r places) := by
  intro g a x β e w T σ td rel al
  simp only [step, Front.answer]
  cases hk : β.key with
  | none => exact Le.pure (.inr ⟨rfl, rel⟩)
  | some key => cases hP : β.seat i r.pid with
    | none => exact Le.pure (.inr ⟨rfl, rel⟩)
    | some P =>
      have o : Only Overt (naming (.of a key.2) r places) := only_naming (fun _ => trivial) fun _ _ => trivial
      simp only [list, Front.list]
      refine le_then (lsem_overt _ _ _ _ o) (rsem_run _ _ _ _ _ o.noDraw) ?_
      have len : (eval (view g w) (naming (.of a key.2) r places)).1.length = 64 := eval_leaves _ (lv_naming _ r places)
      generalize eval (view g w) (naming (.of a key.2) r places) = y at len ⊢
      obtain ⟨mu, d⟩ := y
      dsimp only at len ⊢
      by_cases same : SameList β i d ⟨r.pid, mu, places, r⟩
      swap
      · rw [if_neg same]; exact le_odd
      rw [if_pos same]
      obtain ⟨P₀, hP₀, sits, rS, -, -, pm, nd, pl⟩ := al.1 (by decide)
      have un := al.2.2 le_rfl
      have eS : r.S = P.S := rS.trans (seat_eq hP hP₀).1.symm
      have s := seat_seated td hP
      have nl : β.live d = none := live_none td.lists same sits.1 (by rw [show (⟨r.pid, mu, places, r⟩ : Listed _).more.S = P₀.S from rS]; exact sits.2)
      have qm : Only Quiet (own P.p fun c => halfOf r.pid P.S d c P.p) := only_own fun _ _ => only_halfOf ⟨trivial, fun _ => trivial⟩
      have sm : Only (Settled β) (own P.p fun c => halfOf r.pid P.S d c P.p) := only_own fun _ _ => only_halfOf ⟨trivial, fun _ => trivial⟩
      refine right_then (rsem_run g a.2 w x σ qm.noDraw) ?_
      split_ifs with op dir
      · refine right_then (rsem_run g a.2 w x σ (noDraw_each fun _ => noDraw_halves ..)) ?_
        rw [lsem_bind, rsem_bind, rsem_loop, PMF.bind_bind]
        refine (le_opening places.length fun k => by_contra fun n => by have := rel.read _ n; rw [Used, nl] at this; cases this).bind
          fun ⟨⟨_, w₁⟩, T₁⟩ us ⟨ew, off, shf⟩ => ?_
        dsimp only at ew off shf ⊢
        have k : ∀ z, Settled β (pt z) → w₁ z = w z := by
          rw [ew]; exact put_settled fun y m => by obtain ⟨_, _, -, rfl⟩ := mem_shifted m; show ¬ (β.live d).isSome; rw [nl]; exact nofun
        have rel₁ := tied_list td (rel.rewrite td k) same nl r.places
        have cell : ∀ z, (∀ p S k, z ≠ .shf p S d k) → T₁ z = T z := fun z n => off z fun ⟨p, S, k, e⟩ => n p S k e
        have rd : ∀ z ∈ places, Ready g a.2 β w₁ s T₁ σ z := fun z m => by
          obtain ⟨P', m', e'⟩ := (pl z m).2
          have r' := ready_of td.blocks (rel.rewrite td k) s (un z m).2 (un z m).1 ⟨P', m', e'.trans (seat_eq hP hP₀).1.symm⟩
          exact ⟨by rw [nonces_frame off fun _ _ ⟨_, _, _, h⟩ => by cases h]; exact r'.stage, fun c hc => by rw [cell _ (fun _ _ _ h => by cases h)]; exact r'.full c hc,
            fun y ⟨G, e⟩ => by subst e; rw [cell _ (fun _ _ _ h => by cases h)]; exact r'.new _ ⟨G, rfl⟩⟩
        have nn : (places.map (number β)).Nodup := by
          rw [← pm] at nd
          refine (List.Nodup.of_map _ nd).map_on fun z m z' m' e => List.inj_on_of_nodup_map nd m m' ?_
          obtain ⟨P₁, m₁, -⟩ := (pl z m).2; obtain ⟨P₂, m₂, -⟩ := (pl z' m').2
          exact number_inj td.blocks m₁ m₂ (planned_lt td.blocks (un z m).2 m₁) (planned_lt td.blocks (un z' m').2 m₂) e
        have ev : key.2 = vec a.2 x key.1 := rel.key.2 _ hk
        rw [lsem_bind, ev]
        have rd₁ : ∀ z ∈ places, Ready g a.2 (noteList β i d ⟨r.pid, mu, places, r⟩) w₁ s T₁ σ z := fun z m => ⟨(rd z m).1, (rd z m).2, (rd z m).3⟩
        refine (le_loop (x := x) (r := key.1) (β := noteList β i d ⟨r.pid, mu, places, r⟩) (d := d) s len places us 0 true T₁ σ (by rw [rel.key.1, hk]; rfl) (fun t => by rw [zero_add]; exact shf t)
          (fun n _ => (cell _ fun _ _ _ h => by cases h).trans (by_contra fun n => by have := rel.read _ n; rw [Used, nl] at this; cases this)) rd₁ nn).bind
          fun ⟨⟨y, w₂⟩, T₂⟩ ⟨y', σ₂⟩ ⟨ew₂, lp⟩ => ?_
        dsimp only at ew₂ lp ⊢
        subst ew₂
        rw [pure_bind, lsem_map, lsem_run g a.2 _ _ qm, PMF.pure_map, rsem_pure, eval_settled k sm]
        refine Le.pure (.inr ⟨?_, ?_⟩)
        · rw [lp.bits, ew, ← lp.shifts, shifted]
          exact congrArg (fun l => (_, _, put w l)) (List.ext_getElem (by simp) fun n a b => by simp)
        · refine Tied.same (tied_open (e := e) (β := noteList β i d ⟨r.pid, mu, places, r⟩) (l := ⟨r.pid, mu, places, r⟩) (i := i) ⟨td.blocks.1, td.blocks.2, td.blocks.3, td.blocks.4, td.blocks.5,
            td.blocks.6, td.blocks.7, td.blocks.8, td.blocks.9, td.blocks.10, td.blocks.11⟩ (rel₁.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) s ⟨key.2, hk⟩ (update_self ..)
            (fun i' l' h => (lists_note h).elim (·.2) (same.2 i' l')) eS (fun z m => (un z m).2) rd₁ off
            lp (fun n u h => ?_) (update_self ..) (fun _ h => update_of_ne h ..) fun p => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · rw [coinOf_settled k, coinOf, show (⟨r.pid, mu, places, r⟩ : Listed _).more.S = P.S from eS, ew]; exact view_shifted h
          · simp only [List.mem_append, liveOf, List.mem_map]
            exact or_congr_left ⟨fun ⟨a, m, e⟩ => ⟨_, ⟨a, m, rfl⟩, e⟩, fun ⟨_, ⟨a, m, rfl⟩, e⟩ => ⟨a, m, e⟩⟩
      · exact (dir rfl).elim
      · rw [pure_bind, lsem_map, lsem_run g a.2 _ _ qm, PMF.pure_map, rsem_pure]
        exact Le.pure (.inr ⟨rfl, tied_list td rel same nl r.places⟩)
end Ogive.Three.Proof.CoreTie
