import LedgerRules.QuadSlotDuties
import LedgerRules.LightSync
import LedgerRules.PruneSizes
import LedgerRules.Upgrades
import LedgerRules.LiveTreeNode
/-! hQuad: the further duties of the slot (derivability, sync, pruning, declared constants, upgrades). -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Q : W → Prop} {two cv : Bool} {d m R : Nat}

def wsQuad (o : Ops W) (d : Nat) (c ka : W) (ks : List W) (i : Nat) : List W := (mkRowQuad o d 0 c ka 0 0 false none ks i).ws
theorem wsQuad_sub {e c z ka ks i} (l : depQuad ks ≤ e) (h : AllQ Q (wsQuad o e c z ks i)) (k : Q ka) : AllQ Q (wsQuad o d c ka ks i) := by
  have h := fun j (l : j < 4*e+10) => forall_mem_map.1 h j (mem_range.2 l)
  refine forall_mem_map.2 fun j _ => ?_
  split; · exact k
  by_cases a : j < 5
  · have := h j (by omega); rw [if_neg (by omega)] at this; simpa only [a, ite_true] using this
  · have := h (5 + 4 * min ((j-5)/4) (depQuad ks) + (j-5)%4) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show min ((5 + 4 * min ((j-5)/4) (depQuad ks) + (j-5)%4 - 5)/4) (depQuad ks) = min ((j-5)/4) (depQuad ks) by omega,
      show (5 + 4 * min ((j-5)/4) (depQuad ks) + (j-5)%4 - 5)%4 = (j-5)%4 by omega] at this
    rwa [if_neg (by omega), if_neg a]
/-- what the read of file w needs -/
def Need (o : Ops W) (P : Par) (two cv : Bool) (d : Nat) (Q : W → Prop) (files : Nat → List W) (ka : W) (w : Nat) : Prop :=
  let ks := sortW o (files w); let g := finOf (val o) P cv ka (.ofNat w); let i := Gap.find o.lt ks g
  o.lt (seqQuad o ks i) g = true ∧ o.lt g (seqQuad o ks (i+1)) = true → AllQ Q (wsQuad o d (chQuad o two files (nxt two w)) ka ks i)
theorem runQuad_Q {files ka b j} : ∀ n go rs, runQuad o P two cv d m files ka b j go n = some rs →
    (∀ w, b ≤ w → w < n → (two = false ∨ w % 2 = 1 ∨ w + 1 = n) → Need o P two cv d Q files ka w) → RowsQ Q rs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go rs e h
    cases n with
    | zero => rw [runQuad] at e; cases e; nofun
    | succ w =>
      rw [runQuad] at e
      split at e
      · cases e; nofun
      · simp only at e
        split at e
        · next q =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
          have := nxt_le (two := two) w
          exact forall_mem_cons.2 ⟨⟨h w (by omega) (by omega) (by simp) q, nofun⟩, ih _ (by omega) _ t ht fun v x y z =>
            h v x (by omega) (by cases two <;> simp [nxt] at z ⊢; omega)⟩
        · cases e
variable (c : Closed o Q)
include c
theorem kaQ {mk} (h : Q mk) : Q (kaOf (val o) cv mk) := by unfold kaOf; split; exact c.h1 h; exact h
theorem buildQuad_Q {files n} {ps : Ps W} {rows} (e : buildQuad o P two cv d m R files n ps = some rows) (k : ∀ p ∈ ps, p.1 = true → Q p.2.1 ∧
    ∀ w, p.2.2.toNat ≤ w → w < n → (two = false ∨ w % 2 = 1 ∨ w + 1 = n) → Need o P two cv d Q files (kaOf (val o) cv p.2.1) w) :
    RowsQ Q rows := by
  have pool : ∀ l rs, (∀ y ∈ l, y.1 ∈ ps) → poolQuad o P two cv d m files n l = some rs → RowsQ Q rs := by
    intro l
    induction l with
    | nil => intro rs _ e; cases e; nofun
    | cons y l ih =>
      intro rs h e
      simp only [poolQuad, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨a, ha, t, ht, rfl⟩ := e
      refine forall_mem_append.2 ⟨?_, ih t (fun z q => h z (.tail _ q)) ht⟩
      split at ha
      · exact runQuad_Q _ _ _ ha (k _ (h y (.head _)) ‹_›).2
      · cases ha; nofun
  simp only [buildQuad, Option.bind_eq_some_iff] at e
  obtain ⟨rs, hr, e⟩ := e
  split at e <;> cases e
  refine forall_mem_append.2 ⟨forall_mem_map.2 fun j _ => ?_, forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => ⟨nofun, nofun⟩,
    forall_mem_append.2 ⟨pool _ _ (fun _ q => fst_mem_of_mem_zipIdx q) hr, fun r q => eq_of_mem_replicate q ▸
      ⟨fun _ u => eq_of_mem_replicate u ▸ c.zero, nofun⟩⟩⟩⟩
  unfold portQuad; split
  · next p hp =>
    split
    · next z => exact ⟨forall_mem_singleton.2 (kaQ c (k p (mem_of_getElem? hp) (Bool.and_eq_true_iff.1 z).1).1), nofun⟩
    · exact ⟨forall_mem_singleton.2 c.zero, nofun⟩
  · exact ⟨forall_mem_singleton.2 c.zero, nofun⟩
theorem seqQuadQ {ks} (h : AllQ Q ks) (i) : Q (seqQuad o ks i) := by
  rw [seqQuad, getD_eq_getElem?_getD]
  cases e : (zero o :: ks)[i]? with
  | none => exact c.num _
  | some y => exact (mem_cons.1 (mem_of_getElem? e)).elim (· ▸ c.zero) (h _)
theorem nodeQuadQ {ks} (h : AllQ Q ks) : ∀ l p, Q (nodeQuad o ks l p)
  | 0, p => by unfold nodeQuad; split; exact c.h4 (seqQuadQ c h _) (seqQuadQ c h _) (seqQuadQ c h _) (seqQuadQ c h _); exact c.zero
  | l+1, p => by unfold nodeQuad; split; exact c.h4 (nodeQuadQ h ..) (nodeQuadQ h ..) (nodeQuadQ h ..) (nodeQuadQ h ..); exact c.zero
omit c in
theorem sortQ {l} (h : AllQ Q l) : AllQ Q (sortW o l) := fun x q => h x ((sortW_perm o l).subset q)
theorem linkQuadQ {y w lo l} (a : Q y) (h : AllQ Q l) : Q (linkQuad (val o) y w lo (topQuad o (sortW o l))) :=
  c.H _ _ (by simp only [topQuad, four, forall_mem_cons, a, nodeQuadQ c (sortQ h), true_and]; exact ⟨c.num _, nofun⟩)
theorem chQuadQ {f : Nat → List W} (h : ∀ w, AllQ Q (f w)) : ∀ n, Q (chQuad o two f n)
  | 0 => by rw [chQuad]; exact c.zero
  | w+1 => by rw [chQuad]; exact linkQuadQ c (chQuadQ h _) (h w)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (nxt_le _)
theorem wsQuadQ {y ka ks i} (a : Q y) (k : Q ka) (h : AllQ Q ks) : AllQ Q (wsQuad o d y ka ks i) :=
  forall_mem_map.2 fun j _ => by (repeat' split) <;> first | assumption | exact seqQuadQ c h _ | exact nodeQuadQ c h ..
theorem getD0Q {y : Option W} (h : AllQ Q y.toList) : Q (y.getD (zero o)) := by cases y; exact c.zero; exact h _ (.head _)
omit c
theorem stQuadQ {s : Win W × Ch W} : AllQ Q ((hQuad P two cv d m R).doc s).words ↔ (AllQ Q s.1.s0 ∧ AllQ Q s.1.s1 ∧ AllQ Q s.1.s2) ∧
    AllQ Q s.2.base.toList ∧ AllQ Q s.2.last.toList ∧ AllQ Q s.2.cur.toList ∧ FrQ Q s.1.shut ∧ FrQ Q s.1.cur := by
  simp only [hQuad, words_list, flatMap_cons, flatMap_nil, words_ws, forall_mem_append, ← words_fr, append_nil, and_assoc]
theorem stepQd_inv {s s' : Win W × Ch W} {t v} (e : (hQuad P two cv d m R).step o s t v = .ok s') :
    ∃ w, v.pairs.foldlM (Win.file P two t) s.1 = .ok w ∧ s' = (w.roll P two t, s.2.step o P two t w) := by
  simp only [hQuad] at e
  cases q : v.pairs.foldlM (Win.file P two t) s.1 <;> rw [q] at e <;> cases e
  exact ⟨_, rfl, rfl⟩
theorem hQuad_store {vs : List (View W)} {w l} : (w, l) ∈ (hQuad P two cv d m R).store o vs ↔ w ∈ reads two 0 (P.x vs.length) ∧
    ∃ j g, (gaps o (sortW o (setOf P two vs w)))[j]? = some g ∧ l = g.1 :: g.2 :: wsQuad o (depQuad (sortW o (setOf P two vs w)))
      (chQuad o two (setOf P two vs) (nxt two w)) (zero o) (sortW o (setOf P two vs w)) j := by
  simp only [hQuad, mem_flatMap, mem_map, mem_zipIdx_iff_getElem?, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨_, r, a, b, j, g, e, q⟩ => e ▸ ⟨r, j, a, b, g, q.symm⟩, fun ⟨r, j, a, b, g, q⟩ => ⟨_, r, a, b, j, g, rfl, q.symm⟩⟩

theorem hQuad_pub (two cv d m R) : PubLaw o P (hQuad P two cv d m R) where
  nf := (hGap_pub two 0).nf
  root c _ h := getD0Q c (stQuadQ.1 h).2.2.2.1
  state {Q} c vs s r h := by
    induction r with
    | nil => exact stQuadQ.2 (by simp [hQuad])
    | snoc _ _ e ih =>
      simp only [ViewQ, acts, flatMap_append, forall_mem_append, flatMap_cons, flatMap_nil, append_nil] at h
      obtain ⟨w, e1, rfl⟩ := stepQd_inv e
      obtain ⟨i3, b1, b2, b3, i1⟩ := stQuadQ.1 (ih h.1)
      obtain ⟨⟨a0, a1, a2⟩, _⟩ := winQ.1 (fileQ (K := 0) e1 h.2 (winQ.2 ⟨i3, i1⟩))
      have y := fun u v => forall_mem_singleton.2 (linkQuadQ (w := u) (lo := v) c (getD0Q c b1) a0)
      refine stQuadQ.2 ⟨?_, ?_, ?_, ?_, by simp only [Win.roll]; split <;> simp⟩
      · simp only [Win.roll]; split <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> (repeat' split) <;> first | assumption | simp
      all_goals simp only [Ch.step]; (repeat' split) <;> first | assumption | exact y _ _
  same {s t v _} e x := by
    obtain ⟨w, _, rfl⟩ := stepQd_inv e
    have q : P.turn t = false := by have := (P.x_turn t).1; cases q : P.turn t; rfl; simp [q] at this; omega
    simp only [hQuad, Ch.step, q, Bool.false_eq_true, ite_false]; split <;> rfl
  build c vs ps rows h k e := buildQuad_Q c e fun p mp t => ⟨k p mp t, fun w _ _ _ _ =>
    wsQuadQ c (chQuadQ c (setQ h) _) (kaQ c (k p mp t)) (sortQ (setQ h w))⟩
  store c vs h y my := by
    obtain ⟨_, j, g, e, q⟩ := hQuad_store.1 (show (y.1, y.2) ∈ _ from my)
    have := gapsQ c (setQ h _) g (mem_of_getElem? e)
    rw [q]; exact forall_mem_cons.2 ⟨this.1, forall_mem_cons.2 ⟨this.2, wsQuadQ c (chQuadQ c (setQ h) _) c.zero (sortQ (setQ h _))⟩⟩
  pub c vs h j := by
    simp only [hQuad]; split
    · exact forall_mem_singleton.2 (chQuadQ c (setQ h) _)
    · simp

theorem gotQuad (ho : Gap.Ord o.lt) (sp : Split o P cv) (c : Closed o Q) {vs : List (View W)} {mk w} (q : Q mk)
    (r : w ∈ reads two 0 (P.x vs.length)) (nz : zero o ∉ setOf P two vs w)
    (h : Got o (hQuad P two cv d m R) Q vs mk w) : Need o P two cv d Q (setOf P two vs) (kaOf (val o) cv mk) w := by
  simp only [Need, sp mk]
  intro a
  have out := seqQuad_excl o ho (sortW_sorted o ho _) a.1 a.2
  obtain ⟨x, y, e, i⟩ := Gap.gaps_complete ho (zero o) (zero o) out
  obtain ⟨_, u, ⟨_, _, _, v, t⟩, k⟩ := h ⟨_, hQuad_store.2 ⟨r, _, _, gaps_eq o _ ▸ e, rfl⟩, _, _, _, rfl, .inr (by simpa [inGap, hQuad] using i)⟩
  obtain ⟨_, j, g, e', rfl⟩ := hQuad_store.1 u
  cases v
  rw [← inGap_unique o ho (x := nfOf P (val o) mk (.ofNat w)) nz e' (t.resolve_left fun t => out
    ((show g.1 = nfOf P (val o) mk (.ofNat w) from t.1) ▸ (Gap.gaps_ends (a := g.1) (b := g.2) (gaps_eq o _ ▸ e')).1.resolve_left fun u => t.2 u.2))]
  exact wsQuad_sub (by omega) (fun z mz => k z (.tail _ (.tail _ mz))) (kaQ c q)
theorem hQuad_sync (hP : P.Ok) (ho : Gap.Ord o.lt) (hl : two = true → P.lag = 0) (sp : Split o P cv) (hd : P.lgE + P.dI ≤ 2 * P.dH) :
    SyncLaw o P (hQuad P two cv d m R) where
  kept := by cases two <;> simp [hQuad, hGap]
  len {vs _} r := ⟨fun y m => by
    obtain ⟨_, r', _⟩ := runQuad_hist o hP hl r
    have a := PrunedWindows.set_lt o two hP (PrunedWindows.run_inv o two hP r') y.1
    have dp : depQuad (sortW o (setOf P two vs y.1)) ≤ P.dH := by
      rw [depQuad, length_sortW]
      by_cases u : (setOf P two vs y.1).length / 3 = 0
      · simp [u]
      · have := (Nat.log2_lt u).2 (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a); unfold Par.dF at this; omega
    obtain ⟨_, _, _, _, e⟩ := hQuad_store.1 (show (y.1, y.2) ∈ _ from m)
    rw [e]; simp [wsQuad, mkRowQuad]; omega, fun j => by simp only [hQuad]; split <;> simp⟩
  asks := (hGap_sync (K := 0) hP ho hl (by omega)).asks
  rows := fun {Q} c vs s ps rows mk b n r nz e k q H => buildQuad_Q c e fun p mp t => by
    obtain ⟨_, _, _⟩ := p
    cases k _ mp t
    refine ⟨q, fun w w1 w2 w3 => ?_⟩
    dsimp only at w1
    obtain ⟨ln, s1, s2, _⟩ := H (by omega)
    obtain ⟨_, r', _⟩ := runQuad_hist o hP hl r
    have iv := PrunedWindows.run_inv o two hP r'
    have z : zero o ∉ setOf P two vs w := fun m => nz _ (PrunedWindows.setOf_shown P two m) rfl
    have st : ∀ v, v + two.toNat < P.x n → setOf P two (vs.take n) v = setOf P two vs v := fun v l =>
      PrunedWindows.set_stable two hP iv.fit ln (by have := PrunedWindows.x_shut (P := P) two n; omega)
    have xm := P.x_mono ln
    by_cases a : w + two.toNat < P.x n
    · have lt : (vs.take n).length = n := by simp [ln]
      have on : two = false ∨ w % 2 = 1 ∨ w + 2 = P.x n := by cases two <;> simp at * <;> omega
      have := gotQuad ho sp c q (by rw [lt]; exact (mem_reads two).2 ⟨by omega, a, on⟩) (st w a ▸ z)
        (s1 w ((mem_reads two).2 ⟨w1, a, on⟩))
      unfold Need at this ⊢
      rwa [st w a, chQuad_congr o _ fun v l => st v (by have := nxt_le (two := two) w; omega)] at this
    · have on : two = false ∨ w % 2 = 1 ∨ w + 2 = P.x vs.length := by cases two <;> simp at * <;> omega
      exact gotQuad ho sp c q ((mem_reads two).2 ⟨by omega, by omega, on⟩) z
        (s2 (by omega) w ((mem_reads two).2 ⟨by show P.x n + 2 - (2 + two.toNat) ≤ w; omega, by omega, on⟩))

theorem hQuad_prune (hP : P.Ok) (hl ho hn sp hm hw) (h : P.lgE + 1 < P.dH) : DeclP (hQuad_law (two := two) (cv := cv) o hP hl d m R ho hn sp hm hw) where
  kept := ⟨by simp only [hQuad, hGap, hQuad_law]; omega, by simp only [hQuad_law]; omega⟩
  size := ⟨by simp only [hQuad_law]; omega, by cases two <;> simp [hQuad_law]⟩
  store vs := by
    refine Nat.le_trans ?_ ((hGap_prune (R := 0) hP ho hn hl).store vs)
    simp only [hQuad, hGap, length_flatMap, length_map, length_zipIdx]
    rw [zipIdx_fst fun l : List W => (gaps o (sortW o l)).length, map_map, reads]
    generalize range _ = l
    induction l with
    | nil => simp
    | cons a l ih => rw [filter_cons]; split <;> simp at ih ⊢ <;> omega
/-- the declared constants; ok = the tag is no sentinel -/
theorem hQuad_declA (hP : P.Ok) (hl ho hn sp hm hw) (e : Ends o) (hr : P.room ≤ wideQuad P two d) {ok : W → Nat → Prop}
    (h : ∀ mk w, ok mk w → nfAt o P mk w ≠ zero o ∧ nfAt o P mk w ≠ oneQuad (val o)) :
    Decl (hQuad_law (two := two) (cv := cv) o hP hl d m R ho hn sp hm hw) ok :=
  have k := hQuad_decl (d := d) (K := R) o hP hl ho hn sp hm hw e
  ⟨k.1, k.2.1, fun x ps a b c => k.2.2.2.2.2 x ps a b fun p mp t w l => h _ _ (c p mp t w l), hr⟩
/-- from NC on a list D of calls none of which gives all-ones; N = any slot over hQuad -/
theorem hQuad_declD (hP : P.Ok) (hl ho hn sp hm hw) (e : Ends o) (hr : P.room ≤ wideQuad P two d) (N : Sound o P (hQuad P two cv d m R))
    {D} (nc : Safe.NC o.H (zero o) D) (h1 : ∀ c ∈ D, o.H c.1 c.2 ≠ oneQuad (val o)) :
    Decl (hQuad_law (two := two) (cv := cv) o hP hl d m R ho hn sp hm hw) fun mk w => N.nfC mk (.ofNat w) ⊆ D :=
  hQuad_declA hP hl ho hn sp hm hw e hr fun mk w s => by
    obtain ⟨t, xs, a, b, _⟩ := N.nf_tag mk (.ofNat w)
    rw [show nfAt o P mk w = o.H t xs from b]
    exact ⟨nc.nz _ (s a), h1 _ (s a)⟩
/-- Join with two = false: the sets come from recent views (win_rebuild), the two other links from hr and the held set. -/
theorem hQuad_join (hP : P.Ok) {vs s} (r : Run o P (hQuad P false cv d m R) vs s) {k} (h : k ≤ ((vs.length - 1) / P.E - 1) * P.E) :
    let x := P.x vs.length; let hr := (hQuad P false cv d m R).root o s; let S := setFrom P false k (vs.drop k)
    s.1 = (PrunedWindows.rebuild o P false vs.length k [] (vs.drop k)).strip ∧ s.2.base.getD (zero o) = s.2.last.getD (zero o) ∧
    s.2.last.getD (zero o) = if x < nlink P false vs.length then linkQuad (val o) hr (.ofNat x) (.ofNat x) (topQuad o (sortW o (S x))) else hr := by
  obtain ⟨w, r', a, j⟩ := runQuad_hist (two := false) o hP nofun r
  have i := PrunedWindows.run_inv o false hP r'
  refine ⟨by rw [a, PrunedWindows.win_rebuild o false hP r' h]; rfl, j.base.trans j.last.symm, j.last.trans ?_⟩
  have c : (hQuad P false cv d m R).root o s = chQuad o false (setOf P false vs) (P.x vs.length) := j.cur
  have lg := hP.lag
  have up : ∀ t, t ≤ vs.length - 1 → t / P.E ≤ P.x vs.length + 1 := fun t l => by
    have : t / P.E ≤ (vs.length - 1 - P.lag + P.E) / P.E := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right _ P.E_pos] at this
  have n1 : nlink P false vs.length ≤ P.x vs.length + 1 := up _ (Nat.sub_le ..)
  have n2 : P.x vs.length ≤ nlink P false vs.length := Nat.div_le_div_right (by omega)
  have k1 : k ≤ P.x vs.length * P.E := Nat.le_trans h (Nat.mul_le_mul_right _ (by have := up _ (Nat.le_refl _); omega))
  rw [c, ← PrunedWindows.set_local false hP i.fit (w := P.x vs.length) (Nat.le_trans k1 (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))) k1]
  split
  · rw [show nlink P false vs.length = P.x vs.length + 1 by omega, chQuad]; rfl
  · rw [show nlink P false vs.length = P.x vs.length by omega]
/-- members that differ in the free dials and in cv, d, m, R differ in evidence only -/
theorem hQuad_re (Q cv' d' m' R') : hQuad (P.re Q) two cv' d' m' R' = (hQuad P two cv d m R).re (hQuad (P.re Q) two cv' d' m' R') := rfl
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.hQuad_pub
#print axioms LedgerRules.ChainCircuits.hQuad_sync
#print axioms LedgerRules.ChainCircuits.hQuad_prune
