import Twins.ProgrammedGameHop
import Twins.UnfoldingGraph
import Twins.SetUpBudget
/-! Over beside_sim: the graph that stops at attempts; handles. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} (S : Sys T)
noncomputable section
/-- id and root that the step-1 message y of an attempt states, read from the log -/
def relOf (D : L T) (y : T.M) : Option (T.Id × T.Root) := match (S.st y).1.x with
  | .inl h => (match S.find D (.hdr, h) with | some (.hdr i _ _ r _, _) => some (i, r) | _ => none)
  | .inr r => some ((S.st y).1.id, r)
/-- **The extractor**: as gr, but objects that share step 1 with an attempt in q are not opened. -/
def growSim (q : List T.M) (D : L T) : ℕ → List (Row T) → Node T → List (Row T)
  | 0, l, _ => l
  | n + 1, l, u => if ∃ y ∈ u.ms.getLast?, y ∈ q then l else match run (get D) (S.ver S.reg u), S.tab D u with
    | some o, some W => let x : Name T := (.step (.inl (S.dom u.id u.rk)) (S.len u.id), o.1)
      if x ∈ l.map (·.nm) then l else ⟨x, u.id, u.rk, u.root, W⟩ :: (S.frame u.id W).kids.foldl (growSim q D n) l
    | _, _ => l
def grSim (q : List T.M) (D : L T) (n : ℕ) (us : List (Node T)) : List (Row T) := us.foldl (S.growSim q D n) []
end
/-- c has a row in l, or its id and root were released -/
def Met (rl : List (T.Id × T.Root)) (l : List (Row T)) (c : Node T) : Prop := (∃ r ∈ l, r.Is c) ∨ (c.id, c.root) ∈ rl
/-- a derivation as a list, off the branch, whose paths may end at released roots -/
def LkSim (br : T.Id → T.W → Prop) (rl : List (T.Id × T.Root)) (B : T.C → Option T.V) : List (Row T) → Prop
  | [] => True
  | r :: l => let ks := (S.frame r.id r.W).kids
    ((∃ x, S.valid ⟨r.id, r.rk, x⟩ r.W) ∧ (∀ q ∈ S.pairs r.id (S.Lam r.id r.W), ∃ v ∈ B q.1, S.ok q.2 v) ∧
      S.allow r.id (ks.map (·.id)) ∧ (∀ c ∈ ks, c.rk ≤ r.rk) ∧ run B (S.app r.id r.W (ks.map (·.root))) = some r.root) ∧
    ¬ br r.id r.W ∧ (∀ c ∈ ks, Met rl l c) ∧ LkSim br rl B l
def GraphSim (br : T.Id → T.W → Prop) (rl : List (T.Id × T.Root)) (B : T.C → Option T.V) (us : List (Node T))
    (l : List (Row T)) : Prop := S.LkSim br rl B l ∧ ∀ u ∈ us, Met rl l u
def DescSim (br : T.Id → T.W → Prop) (rl : List (T.Id × T.Root)) (q : List T.M) (D : L T) (ok : Node T → Prop) : Prop :=
  ∀ u, ok u → ∃ o, run (get D) (S.ver S.reg u) = some o ∧ ((∃ y ∈ u.ms.getLast?, y ∈ q) → (u.id, u.root) ∈ rl) ∧
  ((¬ ∃ y ∈ u.ms.getLast?, y ∈ q) → ∃ W, S.tab D u = some W ∧ (∀ l, (∀ c ∈ (S.frame u.id W).kids, Met rl l c) →
    S.LkSim br rl (get D) l → S.LkSim br rl (get D) (⟨S.nm u o, u.id, u.rk, u.root, W⟩ :: l)) ∧ ∀ c ∈ (S.frame u.id W).kids, ok c ∧
    ∀ y z, S.At D c (S.len c.id) y → S.At D u (S.len u.id) z → S.size (older D y) < S.size (older D z))
variable {S} {D D0 F : L T} {br : T.Id → T.W → Prop} {rl : List (T.Id × T.Root)} {q : List T.M} {m : Marks T}
def GInvSim (S : Sys T) (br : T.Id → T.W → Prop) (rl : List (T.Id × T.Root)) (D : L T) (l : List (Row T)) : Prop := S.LkSim br rl (get D) l ∧ (l.map (·.nm)).Nodup ∧
  ∀ r ∈ l, ∃ a o j, run (get D) (S.ver S.reg a) = some o ∧ r.nm = S.nm a o ∧ r.Is a ∧ S.Tm D r.nm j
/-- us: objects whose last steps have fewer than m older entries, m ≤ n -/
theorem growSim_spec (k : S.Keys D) (h : Free S.Clash D) {ok} (d : S.DescSim br rl q D ok) (n : ℕ) : ∀ (us : List (Node T)) l m, m ≤ n →
    (∀ u ∈ us, ok u ∧ ∀ z, S.At D u (S.len u.id) z → S.size (older D z) < m) → S.GInvSim br rl D l →
    let l' := us.foldl (S.growSim q D n) l
    S.GInvSim br rl D l' ∧ l ⊆ l' ∧ (∀ u ∈ us, Met rl l' u) ∧ ∀ r ∈ l', r ∈ l ∨ ∃ j < m, S.Tm D r.nm j := by
  induction n with
  | zero =>
    rintro (_ | ⟨u, us⟩) l m le a i
    · exact ⟨i, List.Subset.refl _, by simp, fun _ => .inl⟩
    · obtain ⟨o, v, -⟩ := d u (a u List.mem_cons_self).1
      obtain ⟨z, x⟩ := ver_at k h List.suffix_rfl v le_rfl
      have := (a u List.mem_cons_self).2 z x; omega
  | succ n ih =>
    intro us
    induction us with
    | nil => exact fun l m _ _ i => ⟨i, List.Subset.refl _, by simp, fun _ => .inl⟩
    | cons u us jh =>
      intro l m le a i
      obtain ⟨⟨a1, a2⟩, a3⟩ := List.forall_mem_cons.1 a
      suffices s : S.GInvSim br rl D (S.growSim q D (n + 1) l u) ∧ l ⊆ S.growSim q D (n + 1) l u ∧ Met rl (S.growSim q D (n + 1) l u) u ∧
          ∀ r ∈ S.growSim q D (n + 1) l u, r ∈ l ∨ ∃ j < m, S.Tm D r.nm j by
        obtain ⟨s1, s2, s3, s5⟩ := s
        obtain ⟨t1, t2, t3, t4⟩ := jh _ m le a3 s1
        exact ⟨t1, fun _ x => t2 (s2 x), List.forall_mem_cons.2 ⟨s3.imp_left fun ⟨r, s3, s4⟩ => ⟨r, t2 s3, s4⟩, t3⟩, fun r x => (t4 r x).elim (s5 r) .inr⟩
      obtain ⟨o, v, d1, d2⟩ := d u a1
      by_cases st : ∃ y ∈ u.ms.getLast?, y ∈ q
      · simp only [growSim, if_pos st]; exact ⟨i, List.Subset.refl _, .inr (d1 st), fun _ => .inl⟩
      obtain ⟨W, tb, lk, ks⟩ := d2 st
      obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl v le_rfl
      have tz := az.tm k v
      simp only [growSim, if_neg st, v, tb]
      split_ifs with e
      · obtain ⟨r, m, e⟩ := List.mem_map.1 e
        obtain ⟨c, o', _, c1, c2, c3, -⟩ := i.2.2 r m
        obtain ⟨e1, e2, e3⟩ := same k h c1 v (c2 ▸ e)
        exact ⟨i, List.Subset.refl _, .inl ⟨r, m, c3.1.trans e1, c3.2.1.trans e2, c3.2.2.trans e3⟩, fun _ => .inl⟩
      obtain ⟨t1, t2, t3, t4⟩ := ih (S.frame u.id W).kids l (S.size (older D z)) (by have := a2 z az; omega)
        (fun c m => ⟨(ks c m).1, fun w aw => (ks c m).2 w z aw az⟩) i
      refine ⟨⟨lk _ t3 t1.1, List.nodup_cons.2 ⟨fun x => ?_, t1.2.1⟩,
        List.forall_mem_cons.2 ⟨⟨u, o, _, v, rfl, ⟨rfl, rfl, rfl⟩, tz⟩, t1.2.2⟩⟩, fun _ x => List.mem_cons_of_mem _ (t2 x),
        .inl ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨.inr ⟨_, a2 z az, tz⟩, fun r x =>
          (t4 r x).imp_right fun ⟨j, p, q⟩ => ⟨j, p.trans (a2 z az), q⟩⟩⟩
      obtain ⟨r, x, p⟩ := List.mem_map.1 x
      rcases t4 r x with q | ⟨j, q, s⟩
      · exact e (List.mem_map.2 ⟨r, q, p⟩)
      · exact q.ne (Tm.uniq h s ((show r.nm = S.nm u o from p) ▸ tz))
theorem DescSim.graph (k : S.Keys D) (h : Free S.Clash D) {ok} (d : S.DescSim br rl q D ok) {us n} (a : ∀ u ∈ us, ok u) (le : S.size D ≤ n) :
    S.GraphSim br rl (get D) us (S.grSim q D n us) ∧ (S.grSim q D n us).length ≤ S.size D := by
  obtain ⟨i, -, t, -⟩ := growSim_spec k h d n us [] (S.size D) le (fun u m => ⟨a u m, fun z x => by
    obtain ⟨_, _, _, _, -, -, -, q1, q2⟩ := x.ch k
    exact size_lt (older_cons (h.get q1)) q2⟩) ⟨trivial, List.nodup_nil, by simp⟩
  refine ⟨⟨i.1, t⟩, ?_⟩
  have := (List.subperm_of_subset i.2.1 (l₂ := (D.filter fun p => S.cls p.1 ≠ .free).map fun p => (S.cls p.1, S.dg p.2))
    fun x m => ?_).length_le
  · rwa [List.length_map, List.length_map, ← List.countP_eq_length_filter] at this
  obtain ⟨r, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨_, _, _, -, -, -, p, p1, p2, p3, -⟩ := i.2.2 r m'
  exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨p1, by simpa using p2⟩, p3.symm⟩
theorem descSim (H : S.Sound) (s : S.Shape m D0 F) (k : S.Keys (m.pub F)) (h : Free (S.EvSim m) F) (e : ∀ y, m.req F y ↔ y ∈ q) :
    S.DescSim m.brn (q.filterMap (S.relOf (m.pub F))) q (m.pub F) fun u => S.Settled (m.pub F) u ∧ S.UnfSim m F u := by
  rintro u ⟨a, x⟩
  have h1 := apartClash (s.free h)
  obtain ⟨o, ⟨v, -⟩, -⟩ := id a
  refine ⟨o, v, fun ⟨y, y1, y2⟩ => List.mem_filterMap.2 ⟨y, y2, ?_⟩, fun n => ?_⟩
  · obtain ⟨x, y', a1, -, a3, a4, -⟩ := ver_parts k v
    cases a3.symm.trans y1
    unfold stm at a1
    split_ifs at a1
    · cases a1; simp [relOf, a4]
    · simp only [run_bind_some, run_ret, Option.some.injEq] at a1
      obtain ⟨w, a1, rfl⟩ := a1
      have := (ask_has k (e := .hdr ..) a1).find h1
      simp only [Ent.cls] at this
      simp [relOf, a4, this]
  have n : ¬ m.Stop F u := fun ⟨y, a, b⟩ => n ⟨y, a, (e y).1 b⟩
  obtain ⟨W, z, f, c⟩ := a.stepSim H s k h n
  obtain ⟨x, -, va, out, ho⟩ := f.valid
  have up := h1.get_mono (older_suffix (m.pub F) z)
  obtain ⟨μ, m1, m2⟩ := Option.bind_eq_some_iff.1 f.one.1
  cases ‹S.UnfSim m F u› with
  | stop y => exact (n y).elim
  | mk f' nb ks =>
    cases f.tab.symm.trans f'.tab
    exact ⟨W, f.tab, fun l p q => ⟨⟨⟨x, va⟩, fun q m => let ⟨v, a, b, _⟩ := f.gates q m; ⟨v, up _ _ a, b⟩,
      ho.allow, fun c m => (ho.kid c m).1, run_mono up f.app⟩, nb, p, q⟩, fun y i => ⟨⟨(c y i).1, ks y i⟩,
      At.falls k h1 (Nat.zero_le _) ⟨μ, [], List.singleton_suffix_iff_getLast?_eq_some.2 m1, rfl, f.one.2, _, rfl, m2⟩
        (kid_key ho i fun l => (f.words.2 l).1)⟩⟩
variable [Fintype T.V] [Nonempty T.V] {Sl : Type} {N : ℕ}
/-- what the machine holds at the end: public state, public log, released (id, root), rows for the blocks -/
noncomputable def held (S : Sys T) (ω : Fin N → Sl) (G : SG T Sl N) (D0 : L T) (blocks : Pb T → List (Node T)) (E : L T) :
    Pb T × L T × List (T.Id × T.Root) × List (Row T) :=
  let b := (S.now ω G D0 E).pb; let V := pubS (S.now ω G D0 E) E; let q := (S.now ω G D0 E.tail).pb.rq
  (b, V, q.filterMap (S.relOf V), S.grSim q V (S.size V) (blocks b))
/-- **Over beside_sim.** μ holds all draws, the wallets' words too. TV accepts the blocks on open calls.
Ap takes released roots as leaves. The last terms are the break term and the handle terms. -/
theorem assembled {J Sec Tau Mu Nu X : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Fintype Mu] [Fintype Nu]
    [Fintype Sl] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J} {light : Prop}
    {p εf η δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A q s0 : ℕ} {D0 : L T} (F : Sec → Tau) (Sy : Tau → Sys T)
    (brn : Tau → T.Id → T.W → Prop) (Gm : Sec → Mu → SG T Sl N) (Sm : Tau → Nu → PG T N) {ix : T.C → X} {τ : ℕ → X}
    (H : ∀ x, (Sy x).Sound ∧ (Sy x).RareRows fam p ε t εf a ∧ (Sy x).Keys D0 ∧ Free (Sy x).Ev D0 ∧
      (∀ y ∈ D0, (Sy x).parse y.1 = none) ∧ (Sy x).size D0 = s0) (l : light → ∀ x c, ¬ (Sy x).isApp c) (η0 : 0 ≤ η)
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A)
    (w : ∀ s μ, (Sy (F s)).Salted η (Gm s μ) (D0.map (·.1)) q ∧ (Gm s μ).Tagged ix τ 0)
    (pre : ∀ x i W, brn x i W → ∃ s, F s = x)
    (zk : ∀ s, (avg fun μ => avg fun ω => (Sy (F s)).bBranch (brn (F s)) D0 ((Gm s μ).prog ω 0 [])) ≤
      (avg fun ν => (Sy (F s)).bBranch (brn (F s)) D0 (Sm (F s) ν)) + δ)
    {I Y : Type} (bd : Tau → Com T) (d : ∀ x c, (Sy x).isApp c → (Sy x).parse c = none) (blocks : Pb T → List (Node T))
    (spl : Tau → Mu → Pb T → List (T.Id × T.Root) → (T.C → Option T.V) → Prop) (h : I → Y) (z : Y)
    (fi : Tau → Mu → Pb T → List (Row T) → List I) (hd : Tau → Mu → Pb T → List (Row T) → (T.C → Option T.V) → Prop)
    (Ap : ∀ x μ b B rl l, (Sy x).Const B → (Sy x).GraphSim (brn x) rl B (blocks b) l → (Sy x).Clean B →
      ¬ Break h z (fi x μ b l) → spl x μ b rl B → hd x μ b l B) :
    let g := fun x => avg fun ν => (Sy x).bBranch (brn x) D0 (Sm x ν)
    let ch := fun X : Tau → Mu → Pb T × L T × List (T.Id × T.Root) × List (Row T) → Prop =>
      avg fun s => avg fun μ => avg fun ω => pr ((Sy (F s)).play ω (Gm s μ) (st0 D0)) D0 fun E =>
        X (F s) μ ((Sy (F s)).held ω (Gm s μ) D0 blocks E)
    ch (fun x μ y => (Sy x).Plain (bd x) (· ∈ y.1.rq) ∧ (∀ u ∈ blocks y.1, (Sy x).AccBoth (bd x) y.1.Hs u) ∧
      spl x μ y.1 y.2.2.1 (get y.2.1)) ≤ kapL light p ε t εf a (s0 + q) + A * (D0.length + q) * η + δ +
      ((avg fun s => g (F s)) - avg g) + Fintype.card Sec / Fintype.card Tau +
      (ch (fun x μ y => Break h z (fi x μ y.1 y.2.2.2)) + ch fun x μ y => hd x μ y.1 y.2.2.2 (get y.2.1)) := by
  intro g ch
  refine le_trans ?_ (add_le_add (beside_sim' F Sy brn Gm Sm H l η0 hA w pre zk) le_rfl)
  simp only [ch, ← avg_add]
  refine avg_mono fun s => avg_mono fun μ => avg_mono fun ω => (pr_mono fun r E x ⟨y1, y2, y3⟩ => ?_).trans
    (pr_or.trans (add_le_add le_rfl pr_or))
  refine by_contra fun n => ?_
  simp only [not_or, not_not] at n
  obtain ⟨⟨⟨w1, w2⟩, f, nb⟩, n1, n2⟩ := n
  obtain ⟨h1, -, K, -⟩ := H (F s)
  have sh := (shape (brn := brn (F s)) (w s μ).1 x (f.mono fun _ _ _ => .inl) nb x.suffix List.suffix_rfl).1
  have k := sh.keys K f x.suffix
  have f1 := apartClash (sh.free f)
  obtain ⟨w2, w3⟩ := w2 E x.suffix List.suffix_rfl
  refine n2 (Ap _ _ _ _ _ _ (k.const f1) ((descSim h1 sh k f fun _ => Iff.rfl).graph k f1 (fun u i => ?_) le_rfl).1
    (clean (d _) f1) n1 y3)
  obtain ⟨M, Rs, M', a, b⟩ := y2 u i
  have := w3 u (.inr ⟨_, ⟨y1.1, y1.2.1, fun y j => y1.2.2 y (now_rq (w s μ).1 f (List.tail_suffix E) j)⟩,
    M, Rs, M', a.mono w2, run_mono w2 b⟩)
  exact ⟨this, (w1 E x.suffix List.suffix_rfl u this).1⟩
/-- **Handles in full twins.** n uniform words are known to all. A logged call in a class has one of them as
digest, or two are equal, with chance at most n Q p + n² p. -/
theorem handles {n Q : ℕ} {p : ℝ} {α} (dg : ∀ g, dens (fun v => S.dg v = g) ≤ p) (P : (Fin n → T.V) → P T α)
    (d : Free (fun _ _ _ => False) D0) (b : ∀ H r E, Ends (P H) D0 r E → S.size E ≤ Q) (b0 : S.size D0 ≤ Q) :
    (avg fun H => pr (P H) D0 fun E => (∃ x ∈ E, S.cls x.1 ≠ .free ∧ ∃ i, S.dg x.2 = S.dg (H i)) ∨
      ∃ i j, i ≠ j ∧ S.dg (H i) = S.dg (H j)) ≤ n * Q * p + n ^ 2 * p := by
  have p0 := (dens_nonneg _).trans (dg S.zero)
  have all : ∀ {A : Type} [Fintype A] (E : Fin n → A → Prop) (y : ℝ), (∀ i, dens (E i) ≤ y) →
      dens (fun a => ∃ i, E i a) ≤ n * y := fun E y h => by
    simpa using dens_list (List.finRange n) E (fun _ => y) fun i _ => h i
  have c1 : ∀ (X : Log (Fin n) T.V) i g, get X i = none → dens (fun H => g = S.dg (ov X H i)) ≤ p := fun X i g e => by
    rw [← avg_ind (i := fun _ => propDecidable _)]
    exact le_trans (by convert (avg_cell e fun v => S.dg v = g).le using 4; exact eq_comm) (dg g)
  have c2 : dens (fun H : Fin n → T.V => ∃ i j, i ≠ j ∧ S.dg (H i) = S.dg (H j)) ≤ n * (n * p) :=
    all _ _ fun i => all _ _ fun j => by
      by_cases e : i = j
      · exact (dens_false fun _ x => x.1 e).trans_le p0
      refine (dens_mono fun _ x => x.2).trans ?_
      rw [← avg_ind (i := fun _ => propDecidable _)]
      have st : ∀ G : (Fin n → T.V) → ℝ, avg (fun H => G (ov [] H)) = avg fun v => avg fun H => G (ov [(i, v)] H) :=
        fun G => by convert avg_step (D := []) (c := i) rfl G
      refine (st fun H => if S.dg (H i) = S.dg (H j) then 1 else 0).trans_le (avg_le fun v => ?_)
      rw [avg_ind]
      convert c1 [(i, v)] j (S.dg v) (by simp [get, e]) using 4
      simp [ov, get]
  have c3 : dens (fun H : Fin n → T.V => ∃ x ∈ D0, S.cls x.1 ≠ .free ∧ ∃ i, S.dg x.2 = S.dg (H i)) ≤ S.size D0 * (n * p) := by
    clear b b0 d
    induction D0 with
    | nil => simp [dens, size]
    | cons x D ih =>
      rw [size_cons, add_comm, add_mul]
      refine dens_or_le (fun _ => (List.exists_mem_cons_iff _ _ _).1) ?_ ih
      split_ifs with e
      · exact (dens_false fun _ y => y.1 e).trans_le (by simp)
      · exact (dens_mono fun _ y => y.2).trans ((all _ _ fun i => c1 [] i _ rfl).trans_eq (one_mul _).symm)
  rw [← avg_ind (i := fun _ => propDecidable _)] at c2 c3
  refine le_trans ?_ ((add_le_add (add_le_add c2 c3) (avg_const (Ω := Fin n → T.V) (Q * (n * p) -
    S.size D0 * (n * p))).le).trans_eq (by ring))
  rw [← avg_add, ← avg_add]
  refine avg_mono fun H => ?_
  have z : (S.size D0 : ℝ) * (n * p) ≤ Q * (n * p) := by gcongr
  split_ifs with e1 e2 e2
  iterate 3 exact pr_le_one.trans (by linarith)
  have fr : ∀ D : L T, Free (fun _ c v => S.cls c ≠ .free ∧ ∃ i, S.dg v = S.dg (H i)) D ↔ Free (fun _ _ _ => False) D ∧
      ¬ ∃ x ∈ D, S.cls x.1 ≠ .free ∧ ∃ i, S.dg x.2 = S.dg (H i) := fun D => by
    induction D with
    | nil => simp [Free]
    | cons x D ih => rw [List.exists_mem_cons_iff, not_or, Free, Free, ih]; tauto
  rw [add_zero, zero_add]
  refine (pr_mono fun r E x y => ⟨E, List.suffix_rfl, b H r E x, fun f => ((fr E).1 f).2 (y.resolve_right e1)⟩).trans
    (budget (fun c => S.cls c ≠ .free) (fun D => S.size D * (n * p)) Q _ (fun D c v _ _ => ?_)
      (fun D h => by have : S.size D ≤ Q := h; gcongr) ((fr D0).2 ⟨d, e2⟩) z)
  rw [size_cons, add_mul]
  split_ifs with e
  · rw [dens_false fun _ y => y.1 e]; simp
  · exact add_le_add le_rfl ((dens_mono fun _ y => y.2).trans ((all _ _ fun i => dg _).trans_eq (one_mul _).symm))
/-- the handle terms of assembled in a full twin: a handle is the digest of a public ledger call, or two are equal -/
theorem handles_game [Fintype Sl] [Nonempty Sl] {n q : ℕ} {p η : ℝ} {ev blocks} (dg : ∀ g, dens (fun v => S.dg v = g) ≤ p)
    (G : (Fin n → T.V) → SG T Sl N) (f : Free ev D0) (w : ∀ H, S.Salted η (G H) (D0.map (·.1)) q) :
    (avg fun H => avg fun ω => pr (S.play ω (G H) (st0 D0)) D0 fun E =>
      (∃ c v i, S.isApp c ∧ get (S.held ω (G H) D0 blocks E).2.1 c = some v ∧ S.dg v = S.dg (H i)) ∨
      ∃ i j, i ≠ j ∧ S.dg (H i) = S.dg (H j)) ≤ n * (S.size D0 + q : ℕ) * p + n ^ 2 * p :=
  (avg_comm _).trans_le (avg_le fun ω => (avg_mono fun H => pr_mono fun _ _ _ => .imp_left fun ⟨c, v, i, x, y, z⟩ =>
    ⟨(c, v), List.mem_of_mem_filter (get_mem y), app_iff.2 x, i, z⟩).trans (handles dg _ (f.mono fun _ _ _ => False.elim)
    (fun H _ _ x => (play_end (w H) (fun c m e => get_none_iff.1 e m) x).2) (Nat.le_add_right _ _)))
end LazyTwins.Sys
