import Potluck.Quantum.Reprog
import Potluck.Quantum.Defs
/-! Game 1 is at most twice Game 2 plus the tests, for fixed presignatures. -/
namespace Faest.Quantum
open Prog hiding pure bind
variable {m d : Nat} {α : Type} {C : Ctx}

theorem Es_rename {r : Query → Query} (hr : ∀ a b, r a = r b → a = b) (L) (f : Fn m → Rat) (H : Fn m) :
    Es (L.map r) (fun H => f fun q => H (r q)) H = Es L f fun q => H (r q) := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, Es_cons, ih]
    refine avg_congr fun a => congrArg _ (funext fun q => ?_)
    by_cases e : q = x
    · subst e; simp only [upd_same]
    · rw [upd_ne _ _ e, upd_ne _ _ fun h => e (hr _ _ h)]

theorem Es_base {D : List Query} {f : Fn m → Rat} (hf : ∀ G G', (∀ q ∈ D, G q = G' q) → f G = f G') (L) {H H' : Fn m}
    (h : ∀ q ∈ D, q ∉ L → H q = H' q) : Es L f H = Es L f H' := by
  induction L generalizing H H' with
  | nil => exact hf _ _ fun q hq => h q hq (by simp)
  | cons x L ih =>
    refine avg_congr fun a => ih fun q hq hn => ?_
    by_cases e : q = x
    · subst e; simp only [upd_same]
    · rw [upd_ne _ _ e, upd_ne _ _ e]; exact h q hq (by simp [e, hn])

theorem route_eq {B : Query → Bool} (hB : ∀ q b, B q = true → B ⟨q.tag, q.inp ++ [b]⟩ = true) {b b' q q'}
    (h : route B b q = route B b' q') : q = q' ∧ (B q = true → b = b') := by
  unfold route at h
  split at h <;> split at h <;> rename_i h1 h2
  · cases q; cases q'; simp at h; simp [h]
  · exact absurd (h ▸ hB q b h1) h2
  · exact absurd (h ▸ hB q' b' h2) h1
  · exact ⟨h, fun x => absurd x h1⟩

/-- The two routes give independent random functions on the block. -/
theorem Es_routes {B : Query → Bool} (hB : ∀ q b, B q = true → B ⟨q.tag, q.inp ++ [b]⟩ = true) {D L : List Query}
    {f : Fn m → Fn m → Rat} (hf : ∀ H H' G G', (∀ q ∈ D, H q = G q) → (∀ q ∈ D, H' q = G' q) → f H H' = f G G')
    (hL : ∀ q ∈ D.filter B, q ∈ L ∧ ∀ b, route B b q ∈ L) (H0) :
    Es L (fun H => f (fun q => H (route B false q)) fun q => H (route B true q)) H0 =
      Es L (fun H => Es (D.filter B) (f H) H) H0 := by
  have sub : ∀ b, ∀ q ∈ (D.filter B).map (route B b), q ∈ L := fun b q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact (hL x hx).2 b
  have other : ∀ b b' (H G : Fn m), b ≠ b' → Same ((D.filter B).map (route B b)) H G →
      (fun q => G (route B b' q)) = fun q => H (route B b' q) := fun b b' H G ne s => funext fun q => s _ fun hq => by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hq
    exact ne ((route_eq hB e).2 (List.mem_filter.1 hx).2)
  have off : ∀ b (H : Fn m), ∀ q ∈ D, q ∉ D.filter B → H (route B b q) = H q := fun b H q h1 h2 => by
    rw [route, ite_eq_right fun h => h2 (List.mem_filter.2 ⟨h1, h⟩)]
  rw [← Es_tower (sub true), ← Es_tower (sub false), ← Es_tower (fun q h => (hL q h).1) (fun H => Es _ (f H) H)]
  refine Es_congr fun H => ?_
  calc _ = Es ((D.filter B).map (route B false)) (fun G => Es (D.filter B) (f fun q => G (route B false q)) H) H := by
        refine Es_congr_on fun G s => ?_
        rw [Es_congr_on (g := fun G' => f (fun q => G (route B false q)) fun q => G' (route B true q))
          fun G' s' => by rw [other true false G G' (by decide) s'], Es_rename (fun _ _ h => (route_eq hB h).1),
          other false true H G (by decide) s]
        exact Es_base (fun _ _ h => hf _ _ _ _ (fun _ _ => rfl) h) _ (off true H)
    _ = Es (D.filter B) (fun G => Es (D.filter B) (f G) H) H := by
        rw [Es_rename (fun _ _ h => (route_eq hB h).1) _ fun G => Es (D.filter B) (f G) H]
        exact Es_base (fun _ _ h => Es_congr fun _ => hf _ _ _ _ h fun _ _ => rfl) _ (off false H)
    _ = _ := Es_congr_on fun G s => (Es_inv _ s).symm

theorem block_append (ch2 : C.Ch2) (a) (q : Query) (b) (h : block C ch2 a q = true) : block C ch2 a ⟨q.tag, q.inp ++ [b]⟩ = true := by
  simp only [block, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h ⊢
  exact ⟨h.1, h.2.trans (List.prefix_append _ _)⟩

theorem blk_eq {ps : List C.Presig} {j p} (h : ps[j]? = some p) : blk ps j = block C p.pub.ch2 p.a := by
  funext q; simp [blk, h]

theorem session_avoids {V : Query → Bool} (w) (p : C.Presig) (mu) (h : ∀ c, V (pt p.pub.ch2 p.a mu c) = false) :
    ((session C w p).fin mu).AtMost V 0 ∧ All (fun r => ∀ q, V q = true → r.2.lookup q = none) ((session C w p).fin mu) := by
  unfold session; generalize 2 ^ 32 = n
  cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true, all_bind]
  · exact ⟨(finish_avoids p mu h).map _, all_of_forall (fun _ _ _ => rfl) _⟩
  · exact ⟨(sample_noQ V n).map _, all_of_forall (fun l q hq => tbl_lookup p.pub.ch2 p.a mu (c := 0) (l := l)
      fun c e => by rw [← e, h] at hq; cases hq) _⟩

theorem Setup.T_eq (X : Setup C α) (w) {j p} (hp : X.ps[j]? = some p) (p' : C.Presig) (hp' : p'.pub = p.pub) (H H')
    (B : QProg C.PreSig C.P.M d α) (s : Live C) (hs : ∀ q, blk X.ps j q = true → s.prog.lookup q = none) (u v) :
    pair (blk X.ps j) H H' (((haltAt C j B s.count).simulate (oracles C X.pk ((X.ps.set j p').map (session C w)))
      (fun s q => s.prog.lookup q) s).bind (.pure ·.1)) u v = X.T w j H H' B s u v := by
  induction B generalizing s u v with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i s hs u v
  | gate U h k ih => exact ih s hs _ _
  | measure b k ih => rw [T, ← ih true s hs, ← ih false s hs]; rfl
  | qquery x put h k ih => exact ih s hs _ _
  | query q k ih =>
    simp only [haltAt, T]
    split <;> rename_i hf
    · rfl
    have same : oracles C X.pk ((X.ps.set j p').map (session C w)) q s = X.hd w q s := by
      clear ih hs
      cases q with
      | ro x => rfl
      | sign a b => rfl
      | pre =>
        have : ((X.ps.set j p')[s.count]?).map (·.pub) = (X.ps[s.count]?).map (·.pub) := by grind
        simp only [hd, oracles, List.getElem?_map, Option.map_map]
        exact congrArg (fun x => Prog.pure (Option.getD x _, _)) this
      | fin i msg =>
        simp only [hd, oracles]
        by_cases h : i < s.count ∧ i ∉ s.used
        · simp only [finishes, decide_eq_true_eq] at hf
          simp only [List.getElem?_map, List.getElem?_set_ne (show j ≠ i by omega)]
        · simp only [ite_eq_right h]
    simp only [QProg.simulate, QProg.bind_assoc, same]
    by_cases hh : hits (blk X.ps j) q = true
    · rw [ite_eq_left hh]
      cases q <;> simp only [hits, Bool.false_eq_true] at hh
      simp only [hd, oracles, askOver, hs _ hh, ask, Prog.bind, QProg.ofProg, QProg.bind, pair, hh, ite_true]
    have : (X.hd w q s).AtMost (blk X.ps j) 0 ∧ All (fun r => r.2.count = (if q.isPre then s.count + 1 else s.count) ∧
        ∀ q, blk X.ps j q = true → r.2.prog.lookup q = none) (X.hd w q s) := by
      clear ih same
      cases q with
      | sign a b => exact ⟨trivial, rfl, hs⟩
      | pre => exact ⟨trivial, rfl, hs⟩
      | ro x =>
        refine ⟨Prog.AtMost.map ?_ _, all_bind.2 (all_of_forall (fun _ => ⟨rfl, hs⟩) _)⟩
        unfold askOver; split
        · trivial
        · exact (atMost_ask (S := C.O) x).mono (by simp only [hits] at hh; simp [hh])
      | fin i msg =>
        by_cases h : (i < s.count ∧ i ∉ s.used) ∧ i < X.ps.length
        · have hi := List.getElem?_eq_getElem h.2
          simp only [finishes, decide_eq_true_eq] at hf
          have av := fun mu => session_avoids (V := blk X.ps j) w X.ps[i] mu fun c => Bool.eq_false_iff.2 fun b => by
            have := X.disj _ _ _ b (X.sub _ _ (X.pts i _ hi mu c)); omega
          rw [hd_fin X w h.1 hi]
          refine ⟨Prog.AtMost.bind (n := 0) (m := 0) (Prog.AtMost.map ((atMost_ask (S := C.O) _).mono ?_) _) fun mu => (av mu).1.map _,
            all_bind.2 (all_of_forall (fun mu => ?_) _)⟩
          · rw [ite_eq_right (c := blk X.ps j ⟨.H20, C.z0 X.pk msg⟩ = true) fun b => nomatch (blk_tag b).1]; omega
          · refine all_bind.2 ((av mu).2.mono fun r hr => all_pure.2 ⟨rfl, fun q hq => ?_⟩)
            simp only [after, List.lookup_append, hr q hq, hs q hq]; rfl
        · rw [hd_refuse X w h]; exact ⟨trivial, rfl, hs⟩
    rw [ite_eq_right hh, pair_ofProg this.1]
    exact ev_congr_on this.2 fun r hr => by rw [← hr.1]; exact ih r.1 r.2 hr.2 u v

noncomputable abbrev acc (p : QProg (RO m) m d Bool) (H : Fn m) : Rat := p.run H (qinit d) b2r

theorem acc_range (p : QProg (RO m) m d Bool) (H) : 0 ≤ acc p H ∧ acc p H ≤ qnorm (qinit d) :=
  ⟨(run_QF H p b2r_range).nonneg _, (run_QF H p b2r_range).le _⟩

def noPresig (C : Ctx) : C.Presig := ⟨noPub C, .replicate _ 0, #[]⟩

def testAt (w : Bool) (A : C.QPreForger) (j : Nat) (pk : PK C.P) (ps : List C.Presig) :=
  testOn C w A j pk ps ((ps.getD j (noPresig C)).pub, (ps.getD j (noPresig C)).a)

theorem within_family (n : Nat) (F : Bool → Nat → QProg (RO m) m d α) :
    ∃ N, ∀ L, Covers L N → ∀ w, ∀ j < n, (F w j).Within L := by
  obtain ⟨N, h⟩ := exists_bound (P := fun (x : Bool × Fin n) N => ∀ L, Covers L N → (F x.1 x.2).Within L) fun x => by
    obtain ⟨N, h⟩ := exists_within (F x.1 x.2); exact ⟨N, fun N' e L c => h L (c.mono e)⟩
  exact ⟨N, fun L c w j hj => h N (Nat.le_refl _) (w, ⟨j, hj⟩) L c⟩

theorem length_bound (D : List Query) : ∃ N, ∀ q ∈ D, q.inp.length < N := by
  induction D with
  | nil => exact ⟨0, by simp⟩
  | cons x D ih => obtain ⟨N, h⟩ := ih; exact ⟨N + x.inp.length + 1, by grind⟩

theorem reprog_fixed (strong) (A : C.QPreForger) (pk) (ps : List C.Presig) :
    ∃ N, ∀ L : List Query, (∀ q : Query, q.tag = .H23 → q.inp.length ≤ N → q ∈ L) → ∀ H0,
      Es L (acc (play C strong A pk (ps.map (session C false)))) H0 ≤
      Es L (fun H => 2 * acc (play C strong A pk (ps.map (session C true))) H + 625 / 72 *
        lsum (List.range ps.length) fun j => acc (testAt false A j pk ps) H + acc (testAt true A j pk ps) H) H0 := by
  by_cases dup : ∃ j < ps.length, ((ps.eraseIdx j).any fun p =>
      p.pub.ch2 = (ps.getD j (noPresig C)).pub.ch2 ∧ p.a = (ps.getD j (noPresig C)).a) = true
  · obtain ⟨j, hj, h⟩ := dup
    refine ⟨0, fun L _ _ => Es_mono fun H => ?_⟩
    have h1 := le_lsum_of_mem (f := fun j => acc (testAt false A j pk ps) H + acc (testAt true A j pk ps) H)
      (fun _ _ => Rat.add_nonneg (acc_range ..).1 (acc_range ..).1) (List.mem_range.2 hj)
    have h2 : ∀ w, acc (testAt w A j pk ps) H = qnorm (qinit A.d) := fun w => by
      rw [testAt, testOn, ite_eq_left h, ← qnorm_qinit2]; exact Rat.one_mul _
    simp only [h2] at h1
    have := acc_range (play C strong A pk (ps.map (session C false))) H
    have := acc_range (play C strong A pk (ps.map (session C true))) H
    clear h h2; grind
  have get : ∀ j < ps.length, ps[j]? = some (ps.getD j (noPresig C)) := fun j hj => by simp [hj]
  let F (w j) := (online C pk ((ps.set j ⟨(ps.getD j (noPresig C)).pub, .replicate _ 0, #[]⟩).map (session C w))
    (haltAt C j (A.run pk) 0)).bind (.pure ·.1)
  obtain ⟨N1, hN1⟩ := within_family ps.length F
  obtain ⟨D, -, hD⟩ := exists_covers (N1 + (12 * C.P.lam + 96))
  obtain ⟨N, hN⟩ := length_bound D
  let X : Setup C (Bits × Bits) :=
    { pk := pk, ps := ps, BL := fun j => D.filter (blk ps j)
      g := fun r s H => (C.verifyBits' pk r.1 r.2).ev H fun ok => b2r (ok && C.isFresh strong s r.1 r.2)
      g01 := fun _ _ _ => ⟨ev_nonneg _ _ fun _ => (b2r_range _).1, ev_le _ _ fun _ => (b2r_range _).2⟩
      sub := fun j q h => (List.mem_filter.1 h).2
      pts := fun j p hp mu c => List.mem_filter.2 ⟨hD _ (by simp [pt, Ctx.z3']; omega), by rw [blk_eq hp, block_pt]⟩
      disj := fun i j q a b => Classical.byContradiction fun ne => dup ⟨j, (blk_tag b).2, by
        have hi := get i (blk_tag a).2
        rw [blk_eq hi] at a; rw [blk_eq (get j (blk_tag b).2)] at b
        exact List.any_eq_true.2 ⟨_, List.mem_eraseIdx_iff_getElem?.2 ⟨i, ne, hi⟩, decide_eq_true (block_inj a b)⟩⟩ }
  refine ⟨N, fun L hL H0 => ?_⟩
  have inL : ∀ j, ∀ q ∈ D.filter (blk ps j), q ∈ L ∧ ∀ b, route (blk ps j) b q ∈ L := fun j q hq => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
    have := hN q h1
    exact ⟨hL q (blk_tag h2).1 (by omega), fun b => by rw [route, ite_eq_left h2]; exact hL _ (blk_tag h2).1 (by simp; omega)⟩
  have hV : ∀ w H, X.V w (A.run pk) {} H (qinit _) = acc (play C strong A pk (ps.map (session C w))) H := fun w H => by
    simp only [acc, play, run_bind, run_ofProg, wins, ev_bind, ev_pure]
    refine congrArg _ (funext fun r => funext fun χ => ?_)
    rw [ev_lift (ev_askOver _ H)]; rfl
  have hW : ∀ w, ∀ j ∈ List.range ps.length, Es L (X.Wj w id j (A.run pk) {} fun _ => qinit _) H0 = Es L (acc (testAt w A j pk ps)) H0 := by
    intro w j hj
    have hj := List.mem_range.1 hj
    have e : acc (testAt w A j pk ps) = fun H => pair (blk ps j) (fun q => H (route (blk ps j) false q))
        (fun q => H (route (blk ps j) true q)) (F w j) (qinit _) (qinit _) := funext fun H => by
      rw [testAt, testOn, ite_eq_right fun h => dup ⟨j, hj, h⟩, blk_eq (get j hj)]; exact run_probe0 ..
    rw [e, Es_routes (f := fun H H' => pair (blk ps j) H H' (F w j) (qinit _) (qinit _)) (by rw [blk_eq (get j hj)]; exact block_append _ _)
      (fun _ _ _ _ a b => pair_within (hN1 D (hD.mono (by omega)) w j hj) a b _ _) (inL j)]
    exact Es_congr fun H => Es_congr fun H' =>
      (X.T_eq w (get j hj) ⟨(ps.getD j (noPresig C)).pub, .replicate _ 0, #[]⟩ rfl H H' (A.run pk) {} (fun _ _ => rfl) _ _).symm
  have hY : ∀ w κ, Es L (X.Y w κ id (A.run pk) {} (fun _ => qinit _) fun _ => qinit _) H0 =
      κ * Es L (acc (play C strong A pk (ps.map (session C w)))) H0 +
      625 / 72 * lsum (List.range ps.length) fun j => Es L (acc (testAt w A j pk ps)) H0 := fun w κ => by
    rw [← lsum_congr (hW w)]
    unfold Setup.Y
    simp only [hV, dist_self, Rat.mul_zero, Rat.add_zero, Es_add, Es_mul_left, Es_lsum, ind_true List.not_mem_nil, Rat.one_mul]
    rfl
  have h := X.main {} (A.run pk) (fun _ _ => rfl) (fun _ => qinit _) (fun _ => qinit _) (fun _ => qinit _) L
    (fun q ⟨j, _, h⟩ => (inL j q h).1) H0
  rw [Es_add, show seen ({} : Live C) = id from rfl] at h
  erw [hY, hY] at h
  simp only [Es_add, Es_mul_left, Es_lsum, lsum_add]
  have arith : ∀ a b c e : Rat, 0 ≤ -1 * a + 625 / 72 * c + (2 * b + 625 / 72 * e) → a ≤ 2 * b + 625 / 72 * (c + e) := by
    clear h hY hW hV inL hL hN hN1 X; grind
  exact arith _ _ _ _ h

end Faest.Quantum
