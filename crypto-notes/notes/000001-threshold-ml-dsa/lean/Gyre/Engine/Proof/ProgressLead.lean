import Gyre.Engine.Proof.ProgressMoves
import Gyre.Engine.Proof.ProgressSets
import Gyre.Engine.Proof.Safe
/-! # The coordinator moves all members along the trail -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {g : Oracle p} (b : Bat p) {s : State p} {U : View p}

variable (H E ω) in
abbrev shared (U : View p) := sharing gyre H E ω b.sid (.dealt b.D b.h :: U)
variable (H E ω) in
abbrev inClear (U : View p) : Plan Fq := (shared H E ω b U).1.map (eval 0)
def opened (s : State p) : ℕ := (s.first.map (·.2.2)).sum
def Fresh (s : State p) (U : View p) : Prop := ∀ V k, (b.sid, V, k) ∈ s.first → V.length ≤ U.length
variable (g) in
def coinAt (U : View p) : Ext Fq := hashVal g (b.sid, .inr (.dealt b.D b.h :: U))
theorem outline_eq (U : View p) : (outline H E b.sid b.D U).map (fun _ => (⟨⟩ : PUnit)) = (shared H E ω b U).1.map fun _ => ⟨⟩ := by
  have h1 := skeleton_eq gyreGood H E b.sid b.D b.h (0 : Vec 5 Fq) 0 U
  have h2 := skeleton_sharing gyreGood H E ω b.sid (.dealt b.D b.h :: U)
  unfold outline
  rw [program_eq]
  exact (congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2)
theorem decode_zero (hp : p.Ok) {J : Finset (Party p)} (hJ : p.f + 1 ≤ #J) {v : List Fq[X]} (low : ∀ x ∈ v, x.natDegree ≤ p.f)
    {x : Party p → List Fq} (hx : ∀ j ∈ J, x j = v.map (eval (point j))) :
    (decode J x v.length).map (· 0) = v.map (eval 0) ∧ ∀ j ∈ J, (decode J x v.length).map (·.at j) = v.map (eval (point j)) := by
  have one (i) (hi : i < v.length) : ∀ j ∈ J, Poly.at (fun k : Fin (p.f + 1) => (∑ j ∈ J, C ((x j).getD i 0) *
      ∏ a ∈ J.erase j, C (point j - point a)⁻¹ * (X - C (point a)) : Fq[X]).coeff k) j = v[i].eval (point j) := by
    have e : ∀ j ∈ J, (x j).getD i 0 = v[i].eval (point j) := fun j hj => by rw [hx j hj, List.getD_eq_getElem _ _ (by simpa)]; simp
    have lo := low _ (List.getElem_mem hi)
    have := Lagrange.eq_interpolate (s := J) (v := point) (f := v[i]) (point_injective hp.1).injOn
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lo.trans_lt hJ))
    rw [Lagrange.interpolate_apply] at this
    have e' : (∑ j ∈ J, C ((x j).getD i 0) * ∏ a ∈ J.erase j, C (point j - point a)⁻¹ * (X - C (point a)) : Fq[X]) = v[i] :=
      (sum_congr rfl fun j hj => by rw [e j hj]; rfl).trans this.symm
    rw [e']
    exact fun j _ => coef_at lo j
  refine ⟨List.ext_getElem (by simp [decode]) fun i h1 h2 => ?_, fun j hj => List.ext_getElem (by simp [decode]) fun i h1 h2 => ?_⟩
  · have hi : i < v.length := by simpa using h2
    simp only [decode, List.getElem_map, List.getElem_range]
    refine (Poly.eval_zero_poly fun k : Fin (p.f + 1) => (∑ j ∈ J, C ((x j).getD i 0) *
      ∏ a ∈ J.erase j, C (point j - point a)⁻¹ * (X - C (point a)) : Fq[X]).coeff k).symm.trans ?_
    rw [← sum_weight_eval hp.1 J ((Poly.natDegree_poly _).trans_lt hJ),
      ← sum_weight_eval hp.1 J ((low _ (List.getElem_mem hi)).trans_lt hJ)]
    exact sum_congr rfl fun j hj => by rw [Poly.eval_poly, one i hi j hj]
  · simp only [decode, List.getElem_map, List.getElem_range]
    exact one i (by simpa using h2) j hj

variable (H E ω) in
/-- All members have taken the event e. -/
structure Stage (s s' : State p) (U : View p) (e : Event p) : Prop where
  mono : Mono gyre H E ω s s'
  frame : Frame b.M b.D s s'
  here : At b.M s' b.D (b.proc (U ++ [e]))
  fresh : Fresh b s' (U ++ [e])
  count : opened s' = opened s + (inClear H E ω b U).front.2.2.length
  kept : ∀ o, e = .shown o → ∀ rho t s1, (shared H E ω b U).1.pre e = .store rho t s1 → ∀ j ∈ b.D,
    ∃ x, (j, (⟨b.M, .dealt b.D b.h :: (U ++ [e]), rho, t⟩ : Name p), x) ∈ s'.disk
theorem Frame.trans' {M : Members p} {J} {a b c : State p} (f : Frame M J a b) (f' : Frame M J b c) : Frame M J a c :=
  ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩
variable (hp : p.Ok) (hT : p.T ≤ #b.D) (k : Keyed gyre H E ω b.task b.D s) (a : At b.M s b.D (b.proc U)) (fr : Fresh b s U)
include k a in
/-- A loop of moves that append e and change nothing else. -/
theorem all_append (e : Event p) (mv : ℕ → Move p) (h : ∀ s', Mono gyre H E ω s s' → Keyed gyre H E ω b.task b.D s' → ∀ j ∈ b.D, ∀ n,
      Acts s' n (b.proc U j) b.M → go H E ω g (call (mv n)) s' = ([], s'.next n (b.proc U j) e)) :
    let s' := (go H E ω g (every b.D b.M mv) s).2
    Mono gyre H E ω s s' ∧ s'.first = s.first ∧ Frame b.M b.D s s' ∧ At b.M s' b.D (b.proc (U ++ [e])) := by
  obtain ⟨m, x, f, t, -⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (Q := fun _ _ => True) (Rp := fun _ _ => True) (X := fun s' => s'.first = s.first)
    (b := b.proc (U ++ [e])) mv (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n m x _ _ hn => by
      rw [h s' m (k.mono m) j hj n ⟨hn, rfl⟩]
      exact ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, x, trivial, rfl, trivial⟩) a rfl
  exact ⟨m, x, f, t⟩
include fr in
theorem stage_of {s' e} (h : Mono gyre H E ω s s' ∧ s'.first = s.first ∧ Frame b.M b.D s s' ∧ At b.M s' b.D (b.proc (U ++ [e])))
    (hn : (inClear H E ω b U).front.2.2 = []) (hs : ∀ o, e ≠ .shown o) : Stage H E ω b s s' U e :=
  ⟨h.1, h.2.2.1, h.2.2.2, fun V n x => (fr V n (h.2.1 ▸ x)).trans (by simp), by simp [opened, h.2.1, hn], fun o x => (hs o x).elim⟩
omit b in
theorem unlocked_note {S : Type} [CommRing S] [Algebra Fq S] (n s1) (τ : ℕ → S) (task : Task p) (V : View p)
    (h : ((programIn gyre H E n s1 τ task).run V).2 = false) : ((programIn gyre H E n s1 τ task).run V).1.front.2.2 = [] := by
  cases task <;> simp only [programIn] at h ⊢ <;> split_ifs at h ⊢
  · exact (hole_batch τ _).notes _ V h
  · rw [Plan.stop_run]; rfl
  · rw [sign_eq] at h ⊢; exact (hole_batch τ _).notes _ V h
  · rw [Plan.stop_run]; rfl
include hp hT k a in
theorem all_parts {v c} (hc : (shared H E ω b U).1 = .sum v c) :
    let G := group b.D
    let y := go H E ω g (every G b.M (.parts · fun _ => some G)) s
    y.2 = s ∧ ((List.range v.length).map fun i => ∑ j ∈ G, (y.1 j).getD i 0) = v.map (eval 0) := by
  intro G y
  obtain ⟨hG, hn⟩ : G ⊆ b.D ∧ #G = 2 * p.f + 1 := ⟨fun j hj => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)), by
    rw [show G = ((b.D.sort (· ≤ ·)).take (2 * p.f + 1)).toFinset from rfl, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
    exact min_eq_left (hp.2.1.trans hT)⟩
  obtain ⟨j₀, hj₀⟩ : b.D.Nonempty := card_pos.1 (by have := hp.2.1; omega)
  have low : ∀ x ∈ v, x.natDegree ≤ 2 * p.f := (hc ▸ (node_at b gyreGood k hj₀ U).2 : (Plan.sum v c).Low p.f).1
  obtain ⟨-, x, -, -, -, r⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (M := b.M) (J := G) (Q := fun _ _ => True) (X := (· = s)) (a := b.proc U) (b := b.proc U)
    (Rp := fun j y => y = (List.range v.length).map fun i =>
      val g (part b.sid (.dealt b.D b.h :: U) G j i ((v.map (eval (point j))).getD i 0)))
    (.parts · fun _ => some G) (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n m x _ _ hn' => by
      subst x
      rw [go_call, host_step ⟨hn', rfl⟩ _ rfl trivial, step_parts gyre H E realHook ω n n _ _ _ _ _ rfl
        (congrArg Prod.fst (node_is b gyreGood k (hG hj) hc)) rfl, if_pos (by rintro i - _ ⟨⟩; exact ⟨hG, hn⟩), val_map]
      refine ⟨.refl _, rfl, trivial, set_same hn', ?_⟩
      simp only [partsOf, val_mapM, List.length_map, Bat.proc]
      exact List.map_congr_left fun i _ => congrArg (val g) (if_pos hj)) (fun j hj => a j (hG hj)) rfl
  refine ⟨x, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  have hi : i < v.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [← parts_sum hp.1 g b.sid (.dealt b.D b.h :: U) G i ((low _ (List.getElem_mem hi)).trans_lt (by omega))]
  refine sum_congr rfl fun j hj => ?_
  rw [show y.1 j = _ from r j hj, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
include hT k a fr in
theorem all_echo' {c} (hc : (shared H E ω b U).1 = .echo c) :
    Stage H E ω b s (go H E ω g (every b.D b.M .pass) (go H E ω g (every b.D b.M .vouch) s).2).2 U .echoed := by
  obtain ⟨m, x, f, t, q, -⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (Q := fun j s => (j, b.sid, Statement.vouch (.dealt b.D b.h :: U)) ∈ s.said)
    (Rp := fun _ _ => True) (X := fun s' => s'.first = s.first) (b := b.proc U) .vouch (fun _ => rfl) (fun _ _ _ m h => m.said h)
    (fun s' j hj n m x _ _ hn => by
      rw [go_of (host_vouch ⟨hn, rfl⟩ rfl (node_is b gyreGood (k.mono m) hj hc))]
      exact ⟨mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, x, List.mem_cons_self .., set_same hn, trivial⟩) a rfl
  obtain ⟨m', x', f', t'⟩ := all_append (g := g) b (k.mono m) t .echoed .pass fun s' m' k' j hj n A => go_of (host_pass A rfl
    (node_is b gyreGood k' hj hc) (m'.said (q j hj)) (hT.trans (card_le_card fun i hi => by
      obtain ⟨n, e, -⟩ := a i hi
      exact mem_filter.2 ⟨mem_univ _, by simp [e], .inr (m'.said (q i hi))⟩)))
  exact stage_of b fr ⟨m.trans m', x'.trans x, Frame.trans' f f', t'⟩ (by simp [inClear, hc, Plan.map, Plan.front]) nofun
include hp hT k a fr in
theorem all_show' {v note c} (hc : (shared H E ω b U).1 = .show v note c) :
    let y := go H E ω g (every b.D b.M .release) s
    let P := decode b.D y.1 v.length
    P.map (· 0) = v.map (eval 0) ∧ Stage H E ω b s (go H E ω g (every b.D b.M (.take · P)) y.2).2 U (.shown (v.map (eval 0))) := by
  intro y P
  have hq := hp.2.1.trans hT
  obtain ⟨j₀, hj₀⟩ : b.D.Nonempty := card_pos.1 (by omega)
  have low : ∀ x ∈ v, x.natDegree ≤ p.f := (hc ▸ (node_at b gyreGood k hj₀ U).2 : (Plan.show v note c).Low p.f).1
  let W : View p := .dealt b.D b.h :: U
  have new : ¬ ∃ n, (b.sid, W, n) ∈ s.first := fun ⟨n, h⟩ => by have := fr _ _ h; simp [W] at this
  obtain ⟨m, x, f, t, q, r⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (Q := fun j s' => (j, b.sid, Statement.shares W (v.map (eval (point j)))) ∈ s'.said ∧
      ((shared H E ω b U).2 = true → ∃ n, (b.sid, W, n) ∈ s'.first)) (Rp := fun j y => y = v.map (eval (point j)))
    (X := fun s' => s'.first = s.first ∨ (shared H E ω b U).2 = true ∧ s'.first = (b.sid, W, note.length) :: s.first) (b := b.proc U)
    .release (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, fun x => (h.2 x).imp fun _ y => m.first y⟩) (fun s' j hj n m x _ _ hn => by
      rw [go_of (host_show ⟨hn, rfl⟩ rfl (node_is b gyreGood (k.mono m) hj hc))]
      cases hl : (shared H E ω b U).2
      · exact ⟨mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, .inl (x.resolve_right fun y => by simp [hl] at y), ⟨List.mem_cons_self .., nofun⟩, set_same hn, rfl⟩
      · refine ⟨mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl, .inr ⟨rfl, ?_⟩,
          ⟨List.mem_cons_self .., fun _ => (mark_first _ _ _ _).2⟩, set_same hn, rfl⟩
        show (if ∃ n, (b.sid, W, n) ∈ s'.first then s'.first else (b.sid, W, note.length) :: s'.first) = _
        rcases x with x | ⟨-, x⟩
        · rw [x, if_neg new]
        · rw [x, if_pos ⟨_, List.mem_cons_self ..⟩]) a (.inl rfl)
  obtain ⟨h0, hP⟩ := decode_zero hp (by omega) low r
  refine ⟨h0, ?_⟩
  obtain ⟨m', x', f', t', q', -⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (Q := fun j s => ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      ∃ x, (j, (⟨b.M, .dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]), rho, t⟩ : Name p), x) ∈ s.disk) (Rp := fun _ _ => True)
    (X := fun s' => s'.first = y.2.first) (b := b.proc (U ++ [.shown (v.map (eval 0))])) (.take · P) (fun _ => rfl)
    (fun _ _ _ m h rho t s1 e => (h rho t s1 e).imp fun _ y => m.disk.subset y) (fun s' j hj n m' x _ _ hn => by
      have val' (i) (hi : i ∈ b.D) : s'.valid b.sid (.shares W (P.map (·.at i))) i := by
        obtain ⟨n, e, -⟩ := a i hi
        exact ⟨by simp [e], .inr (hP i hi ▸ m'.said (q i hi).1)⟩
      have nd := node_is b gyreGood ((k.mono m).mono m') hj hc
      rw [go_of (host_take ⟨hn, rfl⟩ rfl P nd
        ⟨by simp [P, decode], val' j hj, hq.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, val' i hi⟩)⟩), h0]
      cases e : c (v.map (eval 0))
      case store rho t s1 =>
        refine ⟨⟨fun x hx => ?_, fun _ h => h, List.prefix_append .., fun _ h => h, rfl⟩, x, ?_, rfl, trivial⟩
        · refine (List.mem_append.1 hx).imp_right fun hx => ?_
          obtain rfl := List.mem_singleton.1 hx
          have hk : b.task = .keygen := (store_locked gyre H E ω s' _ _ _ (congrArg Prod.fst nd) (congrArg (Plan.map _) e)).1
          have e' : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]))).1 = .store rho t s1 := by
            rw [sharing_snoc, hc, Plan.after_eq]; simp only [Plan.pre, e]; rfl
          simp only [sharing, Bat.sid, hk, Task.keyPoly] at e'
          simp only [keyPoly, Bat.proc, List.cons_append, e']
          rfl
        · rintro _ _ _ ⟨⟩
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      all_goals exact ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, x, nofun, rfl, trivial⟩) t rfl
  have nt : (inClear H E ω b U).front.2.2 = note := by simp [inClear, hc, Plan.map, Plan.front]
  refine ⟨m.trans m', Frame.trans' f f', t', fun V n h => ?_, ?_, fun o _ rho t s1 e j hj => q' j hj rho t s1 ?_⟩
  · rw [x'] at h
    rcases x with x | ⟨-, x⟩ <;> rw [show y.2.first = _ from x] at h
    · exact (fr V n h).trans (by simp)
    · rcases List.mem_cons.1 h with h | h
      · cases h; simp [W]
      · exact (fr V n h).trans (by simp)
  · rw [opened, x', nt]
    rcases x with x | ⟨-, x⟩ <;> rw [show y.2.first = _ from x]
    · cases hl : (shared H E ω b U).2
      · have := unlocked_note _ _ _ _ _ hl
        rw [show ((programIn gyre H E _ _ _ _).run U).1 = _ from hc] at this
        simp [opened, show note = [] from this]
      · exact (new (x ▸ (q j₀ hj₀).2 hl)).elim
    · simp [opened, add_comm]
  · rw [hc] at e; exact e
include hp hT k a in
theorem all_tell' {v c} (hc : (shared H E ω b U).1 = .tell v c) (hl : (shared H E ω b U).2 = true) :
    let y := go H E ω g (every b.D b.M .release) s
    (decode b.D y.1 v.length).map (· 0) = v.map (eval 0) ∧ Mono gyre H E ω s y.2 ∧ Frame b.M b.D s y.2 ∧
      At b.M y.2 b.D (b.proc (U ++ [.told])) ∧ opened y.2 = opened s := by
  intro y
  have hq := hp.2.1.trans hT
  obtain ⟨j₀, hj₀⟩ : b.D.Nonempty := card_pos.1 (by omega)
  have low : ∀ x ∈ v, x.natDegree ≤ p.f := (hc ▸ (node_at b gyreGood k hj₀ U).2 : (Plan.tell v c).Low p.f).1
  obtain ⟨m, x, f, t, -, r⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (Q := fun _ _ => True) (Rp := fun j y => y = v.map (eval (point j)))
    (X := fun s' => opened s' = opened s) (b := b.proc (U ++ [.told])) .release (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n m x _ _ hn => by
      rw [go_of (host_tell ⟨hn, rfl⟩ rfl ((node_is b gyreGood (k.mono m) hj hc).trans (by rw [show (sharing _ _ _ _ _ _).2 = _ from hl]; rfl)))]
      refine ⟨mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl, ?_, trivial, rfl, rfl⟩
      rw [← x]
      show (List.map _ (ite _ _ _)).sum = _
      split <;> simp [opened, State.next]) a rfl
  exact ⟨(decode_zero hp (by omega) low r).1, m, f, t, x⟩
omit b in
theorem tell_locked {S : Type} [CommRing S] [Algebra Fq S] (n s1) (τ : ℕ → S) (task : Task p) (V : View p) {v c}
    (h : ((programIn gyre H E n s1 τ task).run V).1 = .tell v c) : ((programIn gyre H E n s1 τ task).run V).2 = true := by
  obtain ⟨x, hx⟩ := st_run (pre_programIn gyre H E n s1 τ task) V
  generalize (programIn gyre H E n s1 τ task).run V = y at h hx
  obtain ⟨c, l⟩ := y
  subst h
  cases l
  · simp [St, Pre] at hx
  · rfl
omit b in
theorem read_ofFn (x : Ext Fq) : Ext.read ((List.ofFn x).getD · 0) 0 = x := funext fun i => by
  simp only [Ext.read, zero_add]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
include hp hT k a fr in
/-- One step of the coordinator is one event of the trail. -/
theorem lead_step (m : Bytes) {e} (he : nextEvent (coinAt g b) m U (inClear H E ω b U) = some e) (n : ℕ) :
    ∃ s', Stage H E ω b s s' U e ∧
      go H E ω g (lead H E b.sid b.D b.h m (n + 1) U) s = go H E ω g (lead H E b.sid b.D b.h m n (U ++ [e])) s' := by
  have ho := outline_eq (H := H) (E := E) (ω := ω) b U
  rw [lead]
  generalize outline H E b.sid b.D U = o at ho
  cases hc : (shared H E ω b U).1 <;> rw [inClear, hc] at he <;> cases he <;> rw [hc] at ho <;> cases o <;>
    simp only [Plan.map, reduceCtorEq] at ho
  · rename_i v c v' c'
    have hl : v'.length = v.length := by simpa using congrArg List.length (Plan.sum.inj ho).1
    obtain ⟨h1, h2⟩ := all_parts (g := g) b hp hT k a hc
    simp only [go_bind, hl, h1, h2]
    exact ⟨_, stage_of b fr (all_append b k a _ _ fun s' _ k' j hj n A => go_of (host_sums A rfl _ (node_is b gyreGood k' hj hc) (by simp)))
      (by simp [inClear, hc, Plan.map, Plan.front]) nofun, rfl⟩
  · rename_i c c'
    have hr := read_ofFn (coinAt g b U)
    simp only [go_bind, go_hash]
    refine ⟨_, stage_of b fr (all_append (g := g) b k a (.coin (coinAt g b U)) .coin fun s' _ k' j hj n A => ?_)
      (by simp [inClear, hc, Plan.map, Plan.front]) nofun, by rw [← hr]; rfl⟩
    rw [go_call, host_coin A rfl (node_is b gyreGood k' hj hc), val_map]; rfl
  · simp only [go_bind]
    exact ⟨_, all_echo' b hT k a fr hc, rfl⟩
  · rename_i v _ c v' _ c'
    have hl : v'.length = v.length := by simpa using congrArg List.length (Plan.show.inj ho).1
    obtain ⟨h1, h2⟩ := all_show' (g := g) b hp hT k a fr hc
    simp only [go_bind, hl, h1]
    exact ⟨_, h2, rfl⟩
  · simp only [go_bind]
    exact ⟨_, stage_of b fr (all_append b k a _ _ fun s' _ k' j hj n A => go_of (host_message A rfl _ (node_is b gyreGood k' hj hc)))
      (by simp [inClear, hc, Plan.map, Plan.front]) nofun, rfl⟩
theorem inClear_snoc (U : View p) (e) : inClear H E ω b (U ++ [e]) = ((inClear H E ω b U).after e).1 := by
  simp only [inClear, shared, sharing_snoc, Plan.after_map]
include hp hT in
/-- The coordinator's run of a batch. -/
theorem lead_spec (m : Bytes) (n : ℕ) {s U} (k : Keyed gyre H E ω b.task b.D s) (a : At b.M s b.D (b.proc U)) (fr : Fresh b s U) :
    let y := go H E ω g (lead H E b.sid b.D b.h m n U) s
    let z := trail (coinAt g b) m n (inClear H E ω b U) U
    y.1 = z ∧ Mono gyre H E ω s y.2 ∧ Frame b.M b.D s y.2 ∧ (∃ U', z.1 <+: U' ∧ At b.M y.2 b.D (b.proc U')) ∧
      opened y.2 = opened s + notesBefore (inClear H E ω b U) (z.1.drop U.length) ∧
      ∀ W o rho t s1, z.1 = W ++ [.shown o] → U <+: W → (shared H E ω b W).1.pre (.shown o : Event p) = .store rho t s1 →
        ∀ j ∈ b.D, ∃ x, (j, (⟨b.M, .dealt b.D b.h :: z.1, rho, t⟩ : Name p), x) ∈ y.2.disk := by
  have short {U W : View p} {e} (h : U = W ++ [e]) (h' : U <+: W) : False := by
    have := h'.length_le; rw [h] at this; simp at this
  induction n generalizing s U with
  | zero => exact ⟨rfl, .refl _, ⟨rfl, fun _ _ => rfl⟩, ⟨U, List.prefix_refl _, a⟩, by simp [trail, notesBefore, lead, go_pure],
      fun W o _ _ _ h h' => (short h h').elim⟩
  | succ n ih =>
    cases he : nextEvent (coinAt g b) m U (inClear H E ω b U) with
    | some e =>
      obtain ⟨s', st, e'⟩ := lead_step b hp hT k a fr m he n
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (k.mono st.mono) st.here st.fresh
      simp only [e', trail_some _ _ he, ← inClear_snoc]
      obtain ⟨X, hX⟩ := trail_prefix (coinAt g b) m n (inClear H E ω b (U ++ [e])) (U ++ [e])
      refine ⟨h1, st.mono.trans h2, Frame.trans' st.frame h3, h4, ?_, fun W o rho t s1 x y z => ?_⟩
      · rw [h5, st.count, ← hX]; simp [notesBefore, inClear_snoc, add_assoc]
      · by_cases hW : W = U
        · subst hW
          rw [← hX] at x
          obtain ⟨rfl, rfl⟩ : e = .shown o ∧ X = [] := by simpa using x
          intro j hj
          obtain ⟨v, hv⟩ := st.kept o rfl rho t s1 z j hj
          exact ⟨v, by rw [← hX, List.append_nil]; exact h2.disk.subset hv⟩
        · refine h6 W o rho t s1 x (List.prefix_of_prefix_length_le (hX ▸ List.prefix_append _ _) (x ▸ List.prefix_append _ _) ?_) z
          rw [List.length_append, List.length_singleton]
          exact Nat.succ_le_of_lt (lt_of_le_of_ne y.length_le fun l => hW (y.eq_of_length l).symm)
    | none =>
      have ho := outline_eq (H := H) (E := E) (ω := ω) b U
      simp only [trail_none _ _ he, List.drop_length, notesBefore, add_zero]
      rw [lead]
      generalize outline H E b.sid b.D U = o at ho
      cases hc : (shared H E ω b U).1 <;> rw [inClear, hc] at he <;> cases he <;> rw [hc] at ho <;> cases o <;>
        simp only [Plan.map, reduceCtorEq] at ho
      · rename_i v c v' c'
        have hl : v'.length = v.length := by simpa using congrArg List.length (Plan.tell.inj ho).1
        obtain ⟨h1, h2, h3, h4, h5⟩ := all_tell' (g := g) b hp hT k a hc (tell_locked _ _ _ _ _ hc)
        simp only [go_bind, go_pure, hl, h1, inClear, hc, Plan.map, lastOf]
        exact ⟨trivial, h2, h3, ⟨_, List.prefix_append _ _, h4⟩, h5, fun W o _ _ _ h h' => (short h h').elim⟩
      all_goals
        simp only [go_pure, inClear, hc, Plan.map, lastOf]
        exact ⟨trivial, .refl _, ⟨rfl, fun _ _ => rfl⟩, ⟨U, List.prefix_refl _, a⟩, trivial, fun W o _ _ _ h h' => (short h h').elim⟩
end Gyre.Engine.Progress
