import Twins.AttemptGraphHandles
import Twins.LightTwins
/-! Extraction beside simulated proofs from the premises of a light hashed twin, with set-up and history formats. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} {S : Sys T} {b : Com T} {Hs : List (HSys T U)} {br : T.Id → T.W → Prop} {D F : L T}
  {Sl : Type} {N : ℕ}
/-- The branch as one program: the branch frees the root. Nothing else changes. -/
noncomputable def withBr (S : Sys T) (br : T.Id → T.W → Prop) : Sys T :=
  { S with app := fun i W l => if br i W then .ret (S.frame i W).root else S.app i W l }
/-- Won, and each history proof in a node's table has a valid table, read from the public log -/
def WonL (S : Sys T) (Hs : List (HSys T U)) (br : T.Id → T.W → Prop) (ω : _root_.Fin N → Sl) (G : SG T Sl N) (D0 E : L T) :
    Prop := (S.withBr br).Won ω G D0 br E ∧ ∀ F, D0 <:+ F → F <:+ E → let V := ((S.withBr br).marks ω G D0 br).pub F
  ∀ u W z, (S.withBr br).Fine V u W z → ∀ H ∈ Hs, ∀ c ∈ H.hist u.id W, ∃ w ∈ H.tab S V c, H.valid c.x w
/-- the chance, in the programmed game P, that a table read uses the branch while the log without blanks has no Clash -/
noncomputable def bRead [Fintype T.V] (S : Sys T) (brn : T.Id → T.W → Prop) (D0 : L T) (P : PG T N) : ℝ :=
  S.val (fun r V => S.UsesOn brn r V ∧ Free S.Clash V) P ⟨[], 0, 0, D0⟩ [] (D0.map fun p => (.inl p.1, p.2))
theorem br_chain (k d ms) : (S.withBr br).chain k d ms = S.chain k d ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [chain, ih]; rfl
theorem br_ver (κ u) : (S.withBr br).ver κ u = S.ver κ u := by
  have h2 : ∀ k d c bs ss, (S.withBr br).path k d c bs ss = S.path k d c bs ss := fun k d c bs => by
    induction bs with
    | nil => exact fun _ => rfl
    | cons b bs ih => rintro (_ | ⟨s, ss⟩); rfl; simp only [path, ih]; rfl
  have : ∀ k d, (S.withBr br).opn k d u = S.opn k d u := fun k d => funext fun q => by simp only [opn, h2]; rfl
  simp only [ver, br_chain, this]; rfl
theorem Light.sound (Z : S.Light b Hs br) (c : ∀ i, ¬ b.com i) : (S.withBr br).Sound := by
  have h1 : ∀ d ms, (S.withBr br).named d ms = S.named d ms := fun d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [named, ih]; rfl
  have h2 : ∀ d y π ms, (S.withBr br).pads d y π ms = S.pads d y π ms := fun d y π ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [pads, ih]; rfl
  have h3 : ∀ i rk w ks out, (S.withBr br).fold i rk w ks out = S.fold i rk w ks out := fun _ _ _ _ _ => by
    simp only [Sys.fold, br_chain, h1, h2]; rfl
  have h4 : ∀ d t, (S.withBr br).Fits d t → S.Fits d t := fun d t => by
    induction t with
    | nil => exact id
    | cons r t ih => exact fun x => ⟨x.1, x.2.1, ih x.2.2⟩
  refine ⟨⟨Z.noclaim, fun O s W x y z => ?_, fun i rk t ks a f => Z.HFold i rk t ks a (h4 _ _ f)⟩, Z.norec,
    fun s lam R t v0 h l g d e x n => ?_⟩
  · obtain ⟨⟨out, h⟩, e⟩ := Z.HGates O s W x y z
    refine ⟨⟨out, h.head, h.leaf, h.allow, fun c m => ⟨(h.kid c m).1, (congrArg _ (br_ver ..)).trans (h.kid c m).2⟩,
      h.links, fun n => (congrArg _ (h3 ..)).trans (h.fold n)⟩, .inl ?_⟩
    change run _ (if _ then _ else _) = _
    split_ifs with q
    exacts [rfl, e.resolve_right q]
  · obtain ⟨r, g1, g2⟩ := Option.map_eq_some_iff.1 g
    exact Z.HHashed s lam R t v0 h (c _) ⟨l, by rw [g1, ← (Prod.mk.inj g2).1]; rfl, d, x, n⟩
      (by rw [g1, ← (Prod.mk.inj g2).2]; rfl) e
/-- leaving out cells of other classes makes no history event -/
theorem hist_filter {H : HSys T U} {κ : T.C → Prop} (l : H.ls = none) (hκ : ∀ c, κ c → H.parse c = none)
    (h : Free (H.Ev S) F) : Free (H.Ev S) (F.filter fun p => ¬ κ p.1) := by
  have f : ∀ F : L T, H.find S (F.filter fun p => ¬ κ p.1) = H.find S F := fun F => funext fun x => by
    induction F with
    | nil => rfl
    | cons p F ih =>
      by_cases a : κ p.1
      · simpa [List.filter_cons, a, HSys.find, hκ _ a] using ih
      · simp only [List.filter_cons, a, not_false_eq_true, decide_true, ite_true, HSys.find, ih]
  induction F with
  | nil => trivial
  | cons p F ih =>
    by_cases a : κ p.1
    · simpa [List.filter_cons, a] using ih h.tail
    rw [List.filter_cons_of_pos (by simpa using a)]
    refine ⟨by rw [get_filter, if_neg a]; exact h.1, fun e => h.2.1 (e.imp (fun ⟨q, m, x⟩ =>
      ⟨q, List.mem_of_mem_filter m, x⟩) ?_), ih h.tail⟩
    have w : ∀ r k b, H.walk S (F.filter fun p => ¬ κ p.1) k b r = H.walk S F k b r := fun r => by
      induction r with
      | nil => exact fun _ _ => rfl
      | cons j r ih => intro k b; simp only [HSys.walk, f, ih]
    have s : ∀ n b, H.side S (F.filter fun p => ¬ κ p.1) n b = H.side S F n b := fun n b => by
      simp only [HSys.side, l, w, reduceCtorEq, ite_false]
    have t : ∀ n b, H.pre S (F.filter fun p => ¬ κ p.1) n b = H.pre S F n b := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => intro b; simp only [HSys.pre, f, s, ih]
    simp only [HSys.BadCoin, s, t]; exact id
variable [Fintype Sl] {q : ℕ} {η : ℝ} {ω : _root_.Fin N → Sl} {G : SG T Sl N}
theorem play_len {s : St T N} {l D r E} (w : S.Salted η G l q) (hl : ∀ c ∈ l, get D c ≠ none)
    (x : Ends (S.play ω G s) D r E) : r = some (S.adv ω (get E) G s).2 ∧ E.length ≤ D.length + q := by
  have up : ∀ {l : List T.C} {D : L T} {c v}, (∀ c ∈ l, get D c ≠ none) → ∀ x ∈ c :: l, get ((c, v) :: D) x ≠ none :=
    fun {l D c v} h x m => by
      by_cases e : c = x
      · simp [get, e]
      · simpa [get, e] using h x ((List.mem_cons.1 m).resolve_left (Ne.symm e))
  induction G generalizing s l q D with
  | stop => cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
  | ask a k ih => exact ih w hl x
  | call c k ih =>
    unfold Salted at w
    cases x with
    | old g x =>
      simp only [adv, x.keep _ _ g]
      split_ifs at w
      exacts [ih _ (w _) hl x, (ih _ (w.2 _) (List.forall_mem_cons.2 ⟨by simp [g], hl⟩) x).imp_right (by omega)]
    | @new _ _ v _ _ _ g x =>
      simp only [adv, x.keep c v (by simp [get])]
      rw [if_neg fun m => hl c m g] at w
      have := List.length_cons (as := D) (a := (c, v))
      exact (ih _ (w.2 _) (up hl) x).imp_right (by omega)
  | hide f k ih =>
    by_cases n : s.pb.n < N <;> simp only [play, adv, n, dite_true, dite_false] at x ⊢
    swap
    · cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
    have := w.2.2.1
    cases x with
    | old g x => simp only [x.keep _ _ g]; exact (ih _ (w.2.2.2 _) hl x).imp_right (by omega)
    | @new _ _ v _ _ _ g x =>
      simp only [x.keep (f (ω ⟨_, n⟩)) v (by simp [get])]
      have := List.length_cons (as := D) (a := (f (ω ⟨_, n⟩), v))
      exact (ih _ (w.2.2.2 _) (fun c m => up hl c (List.mem_cons_of_mem _ m)) x).imp_right (by omega)
  | shw j k ih =>
    by_cases n : s.pb.lo ≤ j ∧ j < s.pb.n <;> simp only [play, adv, n, and_self, ite_true, ite_false] at x ⊢
    · exact ih _ (w _) hl x
    · cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
theorem hop_topLast [Fintype T.V] [Nonempty T.V] {ev l} (w : S.Salted η G l q) (f : Free ev D) :
    pr (S.play ω G (st0 D)) D (fun E => Free (S.EvSim (S.marks ω G D br)) E ∧ ¬ (S.now ω G D E).bad ∧
      ∃ F, D <:+ F ∧ F <:+ E ∧ S.Uses (S.marks ω G D br) F) ≤ S.bRead br D (G.prog ω 0 []) := by
  refine (pr_mono fun _ E x ⟨g, a, F, b, c, u⟩ => ⟨a, F, b, c, uses_on u fun y m => ?_, apartClash
    ((shape w x (g.mono fun _ _ _ => .inl) a b c).1.free (g.suffix c))⟩).trans
    (hop (s := st0 D) (U := fun r V => S.UsesOn br r V ∧ Free S.Clash V) (f.mono fun _ _ _ => False.elim)
      fun _ => ⟨?_, by simp [st0], by simp [st0]⟩)
  all_goals first
    | exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, .inl ⟨rfl, by simp [st0]⟩⟩)
    | (split_ifs at m; exacts [(by cases m), m])
omit [Fintype Sl] in
def All (S : Sys T) (Hs : List (HSys T U)) (br : T.Id → T.W → Prop) (ω : _root_.Fin N → Sl) (G : SG T Sl N) (D0 E : L T) :
    Prop := let S' := S.withBr br; let m := S'.marks ω G D0 br
  S'.Won ω G D0 br E ∧ Free (S'.EvSim m) E ∧ D0 <:+ E ∧ (S'.now ω G D0 E.tail).pb.rq ⊆ (S'.now ω G D0 E).pb.rq ∧
  ∀ F, D0 <:+ F → F <:+ E → S'.Shape m D0 F ∧ S'.Keys (m.pub F) ∧ ∀ H ∈ Hs, Free (H.Ev S) (m.pub F)
omit [Fintype Sl] in
theorem hist_tab [Nonempty T.V] (Z : S.Light b Hs br) {H} (h : H ∈ Hs) (f : Free (H.Ev S) D) (k : S.Const (get D)) {s W}
    (va : S.valid s W) (g : ∀ q ∈ S.pairs s.id (S.Lam s.id W), ∃ v ∈ get D q.1, S.ok q.2 v) :
    ∀ c ∈ H.hist s.id W, ∃ w ∈ H.tab S D c, H.valid c.x w := fun c hc => by
  obtain ⟨out, o, -⟩ := hist_run (Z.hist H h).1 k (fun _ _ => id) va g
  obtain ⟨v, w1, w2, -⟩ := HSys.readout (Z.hist H h).1 f (o c hc) (by simp [HSys.link, (Z.hist H h).2])
  exact ⟨v, w1, w2⟩
omit [Fintype Sl] in
theorem lkSim_hist [Nonempty T.V] (Z : S.Light b Hs br) (f : ∀ H ∈ Hs, Free (H.Ev S) D) (k : S.Const (get D)) {rl l}
    (lk : (S.withBr br).LkSim br rl (get D) l) : S.HRows Hs (get D) l fun H => H.tab S D := by
  induction l with
  | nil => nofun
  | cons n l ih =>
    refine List.forall_mem_cons.2 ⟨fun X h c hc => ?_, ih lk.2.2.2⟩
    obtain ⟨⟨⟨_, va⟩, g, -⟩, -⟩ := lk
    obtain ⟨v, a, b⟩ := hist_tab Z h (f X h) k va g c hc
    exact ⟨v, a, b, fun n => absurd (Z.hist X h).2 n⟩
omit [Fintype Sl] in
theorem All.wonL [Nonempty T.V] (Z : S.Light b Hs br) {E} (x : S.All Hs br ω G D E) : S.WonL Hs br ω G D E :=
  ⟨x.1, fun F i j u W z e H h => by
    obtain ⟨sh, k, f⟩ := x.2.2.2.2 F i j
    obtain ⟨_, -, va, -⟩ := e.valid
    exact hist_tab Z h (f H h) (k.const (f H h)) va fun q m =>
      let ⟨v, a, b, _⟩ := e.gates q m; ⟨v, (f H h).get_mono (older_suffix _ _) _ _ a, b⟩⟩
theorem light_core [Fintype T.V] [Nonempty T.V] {J Sec Tau Mu Nu X α : Type} [Fintype J] [Fintype Sec] [Fintype Tau]
    [Fintype Mu] [Fintype Nu] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J}
    {p εf εh δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A n0 : ℕ} (Fn : Sec → Tau) (sec : T.Id → T.W → Sec) (su : Tau → P T α)
    (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (Gm : Sec → L T → Mu → SG T Sl N) (Sm : Tau → L T → Nu → PG T N)
    {ix : T.C → X} {τ : ℕ → X} (e0 : 0 ≤ εh) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (hA : ∀ x, (Finset.univ.filter fun i : _root_.Fin N => τ i = x).card ≤ A) :
    let br := fun x i W => Fn (sec i W) = x
    let S' := fun x D => (Sy x D).withBr (br x)
    let g := fun x => ex (fun _ D => if (Sy x D).Keys D then avg fun ν => (S' x D).bRead (br x) D (Sm x D ν) else 0) (su x) []
    (∀ x D, (Sy x D).Light (bd x D) Hs (br x) ∧ (∀ i, ¬ (bd x D).com i) ∧ (Sy x D).RareRows fam p ε t εf a) →
    (∀ s r D, Ends (su (Fn s)) [] r D → (Sy (Fn s) D).Keys D → D.length ≤ n0 ∧
      (∀ y ∈ D, (Sy (Fn s) D).parse y.1 = none ∧ ∀ H ∈ Hs, H.parse y.1 = none) ∧
      (∀ c d i, (Sy (Fn s) D).cls c = .node d i → ∀ H ∈ Hs, H.parse c = none) ∧
      (∀ μ, (S' (Fn s) D).Salted η (Gm s D μ) (D.map (·.1)) q ∧ (Gm s D μ).Tagged ix τ 0) ∧
      (avg fun μ => avg fun ω => (S' (Fn s) D).bRead (br (Fn s)) D ((Gm s D μ).prog ω 0 [])) ≤
        (avg fun ν => (S' (Fn s) D).bRead (br (Fn s)) D (Sm (Fn s) D ν)) + δ) →
    (avg fun s => ex (fun _ D => avg fun μ => avg fun ω => pr ((S' (Fn s) D).play ω (Gm s D μ) (st0 D)) D fun E =>
      ¬ (Sy (Fn s) D).All Hs (br (Fn s)) ω (Gm s D μ) D E) (su (Fn s)) []) ≤
      kapLt p ε t εf a Hs.length εh q + A * (n0 + q) * η + δ + ((avg fun s => g (Fn s)) - avg g) +
      Fintype.card Sec / Fintype.card Tau + avg fun s => pr (su (Fn s)) [] fun D => ¬ (Sy (Fn s) D).Keys D := by
  intro br S' g H h0
  have g1 := avg_preimage Fn g le_rfl (fun x => ex_le fun _ _ _ => by
    split_ifs; exacts [avg_le fun _ => val_one, zero_le_one]) fun x n => ex_le fun _ _ _ => by
    split_ifs; exacts [avg_le fun _ => (val_zero (by rintro _ _ ⟨⟨_, _, _, _, _, _, _, y⟩, -⟩; exact n _ y)).le, le_rfl]
  refine (avg_mono (g := fun s => (kapLt p ε t εf a Hs.length εh q + A * (n0 + q) * η + δ) + g (Fn s) +
    pr (su (Fn s)) [] fun D => ¬ (Sy (Fn s) D).Keys D) fun s => ?_).trans (by rw [avg_add, avg_add, avg_const]; linarith)
  rw [← ex_const (P := su (Fn s)) (D := []) (_ + δ), pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  obtain ⟨Z, c, R⟩ := H (Fn s) D
  have p0 := (dens_nonneg _).trans (R.dg (Sy (Fn s) D).zero)
  by_cases K : (Sy (Fn s) D).Keys D
  swap
  · have : 0 ≤ kapLt p ε t εf a Hs.length εh q := pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) Z R e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
    rw [if_neg K, if_pos K]
    exact (avg_le fun _ => avg_le fun _ => pr_le_one).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨h1, h2, h3, w, zk⟩ := h0 s r D x K
  simp only [S'] at w zk ⊢
  rw [if_pos K, if_neg (not_not.2 K), add_zero]
  generalize Sy (Fn s) D = S at *
  have fr := freeL Z R (x.nodup trivial) h2
  have R' : (S.withBr (br (Fn s))).RareRows fam p ε t εf a := ⟨R.1, R.2, R.3, R.4, R.5, R.6, R.7, R.8, R.9⟩
  have K' : (S.withBr (br (Fn s))).Keys D := ⟨K.1, K.2, K.3⟩
  have fr' := freeL (S := S.withBr (br (Fn s))) (b := bd (Fn s) D) (Hs := ([] : List (HSys T U))) (br := fun _ _ => True)
    ⟨Z.noapp, Z.noclaim, fun O s W x y z => ⟨((Z.sound c).HGates O s W x y z).1, .inr trivial⟩, (Z.sound c).HFold, Z.norec, Z.an,
      Z.HHashed, Z.HCommitted, Z.code, Z.tag, Z.am, nofun⟩ R' (x.nodup trivial) fun y m => ⟨(h2 y m).1, nofun⟩
  have z0 : (S.withBr (br (Fn s))).size D = 0 := List.countP_eq_zero.2 fun y m => by
    have : S.cls y.1 = .free := by simp [cls, (h2 y m).1, Z.noapp]
    exact fun e => of_decide_eq_true e this
  have u : ∀ μ ω (l : List (HSys T U)), l ⊆ Hs → pr ((S.withBr (br (Fn s))).play ω (Gm s D μ) (st0 D)) D
      (fun E => ∃ H ∈ l, ¬ Free (H.Ev S) E) ≤ l.length * (q * εh + q ^ 2 * p / 2) := fun μ ω l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add ((pr_mono fun r E y n => ⟨E, List.suffix_rfl, ?_, n⟩).trans (HSys.budget
        (Z.hist H h).1.toForm R.dg e0 (RH H h) _ (fr.mono fun _ _ _ e => .inr ⟨H, h, e⟩) q))
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
      have := (play_len (w μ).1 (fun c m e => get_none_iff.1 e m) y).2
      obtain ⟨Y, rfl⟩ := y.suffix
      rw [HSys.size, List.countP_append, List.countP_eq_zero (l := D) |>.2 fun y m => by
        simp [(h2 y m).2 H h, (Z.hist H h).2]]
      exact List.countP_le_length.trans (by rw [List.length_append] at this; omega)
  have sg := fun μ => (sim_game' (light := True) (Z.sound c) R' (fun _ => Z.noapp) K' (freeLast (EvL.last fr'))
    (fun y m => (h2 y m).1) η0 hA (w μ).1 (w μ).2 (br (Fn s))).trans (add_le_add le_rfl
      (avg_mono fun ω => hop_topLast (w μ).1 fr))
  have dt : ∀ μ ω r E, Ends ((S.withBr (br (Fn s))).play ω (Gm s D μ) (st0 D)) D r E →
      ¬ S.All Hs (br (Fn s)) ω (Gm s D μ) D E → ¬ ((S.withBr (br (Fn s))).Won ω (Gm s D μ) D (br (Fn s)) E ∧
      Free ((S.withBr (br (Fn s))).EvSim ((S.withBr (br (Fn s))).marks ω (Gm s D μ) D (br (Fn s)))) E ∧
      ¬ ((S.withBr (br (Fn s))).now ω (Gm s D μ) D E).bad) ∨ ∃ H ∈ Hs, ¬ Free (H.Ev S) E := fun μ ω r E y n => by
    refine by_contra fun m => ?_
    obtain ⟨m1, f, nb⟩ := not_not.1 (not_or.1 m).1
    have m2 : ∀ H ∈ Hs, Free (H.Ev S) E := fun H h => not_not.1 fun x => m (.inr ⟨H, h, x⟩)
    refine n ⟨m1, f, y.suffix, now_rq (w μ).1 f (List.tail_suffix E), fun F i j => ?_⟩
    have sh := (shape (brn := br (Fn s)) (w μ).1 y (f.mono fun _ _ _ => .inl) nb i j).1
    exact ⟨sh, sh.keys K' (f.suffix j) i, fun H h => hist_filter (Z.hist H h).2 (fun c k =>
      let ⟨d, i, e⟩ := sh.tree F List.suffix_rfl c k; h3 c d i e H h) ((m2 H h).suffix j)⟩
  have := avg_mono fun μ => (avg_mono fun ω => (pr_mono (dt μ ω)).trans (pr_or.trans (add_le_add le_rfl
    (u μ ω Hs fun _ => id)))).trans ((avg_add _ _).trans_le (add_le_add (sg μ) (avg_const _).le))
  refine this.trans ?_
  · rw [avg_add, avg_add, avg_const, avg_const, z0, zero_add]
    have : (A : ℝ) * (D.length + q) * η ≤ A * (n0 + q) * η := by gcongr
    have : 0 ≤ q * p := by positivity
    simp only [kapL, kapRows, kapLt, ite_true]
    linarith
/-- **Extraction beside simulated proofs** (light, hashed). τ = F(s), s uniform; set-up, circuits and key may depend on τ.
Terms: κ without ledger row and δ_K, the hidden-leaf event, the stops (premise zk), prg, the ledger row, δ_K. -/
theorem beside_sim_light [Fintype T.V] [Nonempty T.V] {J Sec Tau Mu Nu X α : Type} [Fintype J] [Fintype Sec] [Fintype Tau]
    [Fintype Mu] [Fintype Nu] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J}
    {p εf εh δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A n0 : ℕ} (Fn : Sec → Tau) (sec : T.Id → T.W → Sec) (su : Tau → P T α)
    (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (Gm : Sec → L T → Mu → SG T Sl N) (Sm : Tau → L T → Nu → PG T N)
    {ix : T.C → X} {τ : ℕ → X} (e0 : 0 ≤ εh) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (hA : ∀ x, (Finset.univ.filter fun i : _root_.Fin N => τ i = x).card ≤ A) :
    let br := fun x i W => Fn (sec i W) = x
    let S' := fun x D => (Sy x D).withBr (br x)
    let g := fun x => ex (fun _ D => if (Sy x D).Keys D then avg fun ν => (S' x D).bRead (br x) D (Sm x D ν) else 0) (su x) []
    (∀ x D, (Sy x D).Light (bd x D) Hs (br x) ∧ (∀ i, ¬ (bd x D).com i) ∧ (Sy x D).RareRows fam p ε t εf a) →
    (∀ s r D, Ends (su (Fn s)) [] r D → (Sy (Fn s) D).Keys D → D.length ≤ n0 ∧
      (∀ y ∈ D, (Sy (Fn s) D).parse y.1 = none ∧ ∀ H ∈ Hs, H.parse y.1 = none) ∧
      (∀ c d i, (Sy (Fn s) D).cls c = .node d i → ∀ H ∈ Hs, H.parse c = none) ∧
      (∀ μ, (S' (Fn s) D).Salted η (Gm s D μ) (D.map (·.1)) q ∧ (Gm s D μ).Tagged ix τ 0) ∧
      (avg fun μ => avg fun ω => (S' (Fn s) D).bRead (br (Fn s)) D ((Gm s D μ).prog ω 0 [])) ≤
        (avg fun ν => (S' (Fn s) D).bRead (br (Fn s)) D (Sm (Fn s) D ν)) + δ) →
    (avg fun s => ex (fun _ D => avg fun μ => avg fun ω => pr ((S' (Fn s) D).play ω (Gm s D μ) (st0 D)) D fun E =>
      ¬ (Sy (Fn s) D).WonL Hs (br (Fn s)) ω (Gm s D μ) D E) (su (Fn s)) []) ≤
      kapLt p ε t εf a Hs.length εh q + A * (n0 + q) * η + δ + ((avg fun s => g (Fn s)) - avg g) +
      Fintype.card Sec / Fintype.card Tau + avg fun s => pr (su (Fn s)) [] fun D => ¬ (Sy (Fn s) D).Keys D :=
  fun H h0 => (avg_mono fun _ => ex_mono fun _ _ _ => avg_mono fun _ => avg_mono fun _ => pr_mono fun _ _ _ n x =>
    n (x.wonL (H _ _).1)).trans (light_core Fn sec su Sy bd Gm Sm e0 η0 δ0 RH hA H h0)
/-- **Over beside_sim**, light and hashed, with set-up and history formats. μ holds all draws, the wallets'
words too. The last premise takes released roots as leaves; brk is a break, hd a handle event. -/
theorem splice_light [Fintype T.V] [Nonempty T.V] {J Sec Tau Mu Nu X α : Type} [Fintype J] [Fintype Sec] [Fintype Tau]
    [Fintype Mu] [Fintype Nu] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J}
    {p εf εh δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A n0 : ℕ} (Fn : Sec → Tau) (sec : T.Id → T.W → Sec) (su : Tau → P T α)
    (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (Gm : Sec → L T → Mu → SG T Sl N) (Sm : Tau → L T → Nu → PG T N)
    {ix : T.C → X} {τ : ℕ → X} (e0 : 0 ≤ εh) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (hA : ∀ x, (Finset.univ.filter fun i : _root_.Fin N => τ i = x).card ≤ A)
    (blocks : Pb T → List (Node T)) (spl : Tau → Mu → Pb T → List (T.Id × T.Root) → Prop)
    (brk hd : Tau → Mu → Pb T → List (Row T) → (HSys T U → HNode T U → Option U.W) → Prop) :
    let br := fun x i W => Fn (sec i W) = x
    let S' := fun x D => (Sy x D).withBr (br x)
    let g := fun x => ex (fun _ D => if (Sy x D).Keys D then avg fun ν => (S' x D).bRead (br x) D (Sm x D ν) else 0) (su x) []
    (∀ x D, (Sy x D).Light (bd x D) Hs (br x) ∧ (∀ i, ¬ (bd x D).com i) ∧ (Sy x D).RareRows fam p ε t εf a) →
    (∀ s r D, Ends (su (Fn s)) [] r D → (Sy (Fn s) D).Keys D → D.length ≤ n0 ∧
      (∀ y ∈ D, (Sy (Fn s) D).parse y.1 = none ∧ ∀ H ∈ Hs, H.parse y.1 = none) ∧
      (∀ c d i, (Sy (Fn s) D).cls c = .node d i → ∀ H ∈ Hs, H.parse c = none) ∧
      (∀ μ, (S' (Fn s) D).Salted η (Gm s D μ) (D.map (·.1)) q ∧ (Gm s D μ).Tagged ix τ 0) ∧
      (avg fun μ => avg fun ω => (S' (Fn s) D).bRead (br (Fn s)) D ((Gm s D μ).prog ω 0 [])) ≤
        (avg fun ν => (S' (Fn s) D).bRead (br (Fn s)) D (Sm (Fn s) D ν)) + δ) →
    (∀ x D μ b B rl l tb, (Sy x D).Const B → (S' x D).GraphSim (br x) rl B (blocks b) l → (Sy x D).HRows Hs B l tb →
      spl x μ b rl → brk x μ b l tb ∨ hd x μ b l tb) →
    let ch := fun X : Tau → L T → Mu → Pb T × L T × List (T.Id × T.Root) × List (Row T) → Prop => avg fun s =>
      ex (fun _ D => avg fun μ => avg fun ω => pr ((S' (Fn s) D).play ω (Gm s D μ) (st0 D)) D fun E =>
        X (Fn s) D μ ((S' (Fn s) D).held ω (Gm s D μ) D blocks E)) (su (Fn s)) []
    ch (fun x D μ y => (∀ z ∈ y.1.rq, ∀ R, (Sy x D).links ((Sy x D).st z).1.id R = []) ∧
      (∀ u ∈ blocks y.1, (S' x D).AccBoth (bd x D) y.1.Hs u) ∧ spl x μ y.1 y.2.2.1) ≤
      kapLt p ε t εf a Hs.length εh q + A * (n0 + q) * η + δ + ((avg fun s => g (Fn s)) - avg g) +
      Fintype.card Sec / Fintype.card Tau + (avg fun s => pr (su (Fn s)) [] fun D => ¬ (Sy (Fn s) D).Keys D) +
      (ch (fun x D μ y => brk x μ y.1 y.2.2.2 fun H => H.tab (Sy x D) y.2.1) +
        ch fun x D μ y => hd x μ y.1 y.2.2.2 fun H => H.tab (Sy x D) y.2.1) := by
  intro br S' g H h0 Ap ch
  refine le_trans ?_ (add_le_add (light_core Fn sec su Sy bd Gm Sm e0 η0 δ0 RH hA H h0) le_rfl)
  simp only [ch, ← avg_add, ← ex_add]
  refine avg_mono fun s => ex_mono fun _ D _ => avg_mono fun μ => avg_mono fun ω =>
    (pr_mono fun r E x ⟨y1, y2, y3⟩ => (Classical.em _).symm.imp_right fun al => ?_).trans (pr_or.trans (add_le_add le_rfl pr_or))
  obtain ⟨⟨w1, w2⟩, f, i, rq, w3⟩ := al
  obtain ⟨Z, c, -⟩ := H (Fn s) D
  obtain ⟨sh, k, fh⟩ := w3 E i List.suffix_rfl
  have f1 := apartClash (sh.free f)
  obtain ⟨w2, w3⟩ := w2 E i List.suffix_rfl
  have gr := ((descSim (Z.sound c) sh k f fun _ => Iff.rfl).graph k f1 (fun u j => by
    obtain ⟨M, Rs, M', a, b⟩ := y2 u j
    have := w3 u (.inr ⟨_, ⟨c, Z.tag, fun y j => y1 y (rq j)⟩, M, Rs, M', a.mono w2, run_mono w2 b⟩)
    exact ⟨this, (w1 E i List.suffix_rfl u this).1⟩) le_rfl).1
  exact Ap _ _ _ _ _ _ _ _ (k.const f1) gr (lkSim_hist Z fh (k.const f1) gr.1) y3
end LazyTwins.Sys
