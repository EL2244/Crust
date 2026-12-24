import Gyre.Keyed.Witness.Begin
import Gyre.Keyed.Proof.FollowCore
/-! # Witness: on toy primitives at 3 of 4, a run of the real parties on the real service stores a share of a key

The coordinator knows the dealers' polynomials, and the toy's signatures always pass. -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {enc : Text P4 T4 → Bytes} {z : Seeds P4.N T4} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The table: streams that give the polynomials `c` at the rows of the batch, the challenges of views 1, and those of dealings 0. -/
def table4 (c : Party P4 → Rows P4 (Engine.Poly P4)) : (x : In P4 T4) → x.Out
  | .stream _ sid i l => inlay sid.rows (fun t => (trim sid.rows (c i) t).at l) 0
  | .coin _ _ => Ext.of 1
  | .mask .. | .half .. | .tagKey .. | .tag .. => 0
  | .kappa .. => Classical.arbitrary _
  | .pad .. => 0
  | .deal .. => 0
theorem spread_inlay {p : Setup} (r : ℕ) (hr : r ≤ p.rows) (hp : p.rows + 16 ≤ 2 ^ 25) (v : Rows p Fq)
    (hv : ∀ t : Fin (p.rows + 16), r ≤ t.val → t.val < p.rows → v t = 0) : spread (p := p) r (inlay r v 0) = v := by
  funext t
  have ht := t.isLt
  unfold spread inlay nth
  split_ifs <;> simp_all <;> omega
theorem points_table (c : Party P4 → Rows P4 (Engine.Poly P4)) (i : Party P4) (k : Party P4 → Key) :
    pointsOf' (table4 c) sid4 i k = trim (Batch.rows sid4) (c i) := by
  funext t
  have hr : Batch.rows sid4 ≤ P4.rows := min_le_left _ _
  have e (l : Party P4) : spread (Batch.rows sid4) (table4 c (.stream (k l) sid4 i l)) t = (trim (Batch.rows sid4) (c i) t).at l := by
    show spread _ (inlay _ _ 0) t = _
    rw [spread_inlay _ hr (by decide) _ fun t a b => by simp [trim, a, b, Poly.at]]
  unfold pointsOf'
  simp only [e]
  exact through_at Engine.Witness.roomy_four.1 (by decide) i _
variable (c : Party P4 → Rows P4 (Engine.Poly P4))
/-- Coins that give the polynomials `c` to the processes of the honest parties. -/
def coins4 : Coins P4 := fun n => if h : n.val < 3 then c ⟨n.val, by have : P4.N = 4 := rfl; omega⟩ else 0
theorem coins4_of (i : Party P4) (hi : i ∈ Dh) : (coins4 c).of ((M4 i).getD 0) = c i := by
  have : i.val < 3 := by revert hi; decide +revert
  have h6 : i.val < P4.procs := by have : P4.procs = 6 := rfl; omega
  simp only [M4, if_pos hi, Option.getD_some, Coins.of, nth, dif_pos h6, coins4, dif_pos this]
abbrev bat4 : Engine.Witness.Bat P4 := Engine.Witness.whole (coins4 c) .keygen M4
variable (H E) in
/-- The engine's sharing of the batch, after the events `U`. -/
def sh4 (U : List (Event P4)) : Plan Fq[X] × Bool :=
  sharing gyre H E (coins4 c) (bat4 c).sid (.dealt (bat4 c).D (bat4 c).h :: U)
variable (H E) in
def plc4 (j : Party P4) (U : List (Event P4)) : Plan Fq × Bool := ((sh4 H E c U).1.map (eval (point j)), (sh4 H E c U).2)
theorem honest4 : Engine.Witness.honest P4 = Dh := by decide
theorem place4 {k : Party P4 → Party P4 → Key} {base : Party P4 → Proc P4 T4} {s : State P4 T4} (hb : Begun z (table4 c) k base s)
    {j : Party P4} (hj : j ∈ L4) (U : List (Event P4)) (s' : State P4 T4) (sd : List (Claim P4 T4)) :
    place Γ H E s' { base j with script := some ⟨Dh, heads4 z (table4 c) k, U⟩, said := sd } = plc4 H E c j U := by
  obtain ⟨-, hp, hjob, hm, -, -, -, hpt⟩ := hb j hj
  have suite : place Γ H E s' { base j with script := some ⟨Dh, heads4 z (table4 c) k, U⟩, said := sd } =
      place gyre H E s' { base j with script := some ⟨Dh, heads4 z (table4 c) k, U⟩, said := sd } := by
    unfold place; simp only [hm, hjob]; rfl
  rw [suite]
  have kk : Engine.Witness.Keyed gyre H E (coins4 c) (bat4 c).task {j} (⟨[], [], [], [], []⟩ : Engine.State P4) := fun _ _ _ e => by cases e
  have nd := (Engine.Witness.node_at (bat4 c) gyreGood kk (mem_singleton_self j) U).1
  unfold plc4 sh4
  rw [← nd]
  unfold place node
  simp only [hm, hjob]
  rw [show (bat4 c).D = Dh from honest4]
  congr 2
  funext x
  unfold tape
  refine sum_congr rfl fun i hi => ?_
  rw [hpt i hi, points_table]
  congr 1
  simp only [pointsOf, bat4, Engine.Witness.whole, honest4, if_pos hi, header, Option.bind_some, Option.elim_some, coins4_of c i hi]
  rfl
theorem frame4 {g : (x : In P4 T4) → x.Out} (hg : g = table4 c) {k : Party P4 → Party P4 → Key} {base : Party P4 → Proc P4 T4}
    {s : State P4 T4} (hb : Begun z g k base s) :
    Frame (Γ := Γ) (H := H) (E := E) L4 (·.val) base Dh (heads4 z g k) (M4, fun _ => ()) .keygen (plc4 H E c) where
  hon := by decide
  nd := by decide
  ni := fun _ _ _ _ e => Fin.ext e
  mem := fun j hj => (hb j hj).2.2.2.1
  job := fun j hj => (hb j hj).2.2.1
  party := fun j hj => (hb j hj).2.1
  live := fun j hj => (hb j hj).2.2.2.2.1
  place := fun j hj U s' sd => by subst hg; exact place4 c hb hj U s' sd
theorem plans4 : Plans L4 (plc4 H E c) (sh4 H E c) where
  at_ := fun _ _ _ => rfl
  snoc := fun U e => Engine.Witness.sharing_snoc (bat4 c) U e
  low := fun U => (Engine.Witness.node_at (bat4 c) gyreGood (s := ⟨[], [], [], [], []⟩) (J := {0})
    (fun _ _ _ e => by cases e) (mem_singleton_self 0) U).2
/-- The one signature of the toy scheme. -/
def sig4 : T4.sig.Sig := ()
variable (H E) in
/-- The whole honest run: start, deal, test, follow a path to the lock, the echo and the seed, and release and take the last values. -/
def run4 (Γ : Suite) (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)) (enc : Text P4 T4 → Bytes) : Code P4 T4 (State P4 T4) :=
  begin4 enc Γ H E >>= run enc Γ H E (movesAlong L4 (·.val) M4 sig4 (sh4 H E c) [] V ++
    ((L4.map fun j => .release j.val) ++ L4.map fun j => .take j.val (polysOf (sh4 H E c V).1) (sigs M4 sig4)))
theorem key_run (a : List Fq) (f : List Fq → List Fq → Rho × Vec 6 Fq) (g : List Fq → List Fq) :
    (Circ.ask ⟨[], a⟩ fun o => .ask ⟨[], g o⟩ fun o' => .ret (f o o') : Circ Fq _).run.2 = f a (g a) := by
  simp [Circ.run, Round.value]
attribute [local irreducible] rhoVec tVec rhoOf tOf in
/-- The run on a tape that gives the material `k`: member 0 stores a share under the key of `k`. -/
theorem stores_with {κ : KeyTape Fq} {o k} (hk : (keyPrepare κ).run = (o, some k)) (ho : (o.map List.length).sum ≤ 16 ^ 6) : ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)), ∀ (enc : Text P4 T4 → Bytes) (z : Seeds P4.N T4),
    (∀ i l, T4.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) →
    Ends z (table4 c) (fun s => (∃ x ∈ s.procs[0]?, x.party = 0) ∧ ∃ name v, (0, name, v) ∈ s.disk ∧ (name.rho, name.t) = (keyFinish E k).run.2)
      (run4 H E Γ c V enc) := by
  have hp := Engine.Witness.roomy_four
  obtain ⟨c, hc⟩ := Engine.Witness.realize hp.ok.1 fun y => nth κ (y - 2944)
  set b := bat4 c
  have hκ : (keyPrepare fun i => tapeClear (coins4 c) b.M b.D b.h (2944 + i)).run = (o, some k) := by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hk
    have := hc (coins4 c) .keygen M4 (fun i hi => coins4_of c i (honest4 ▸ hi)) (2944 + i) (lt_of_lt_of_le (by have := i.2; omega) (hp.key _))
    rw [Nat.add_sub_cancel_left, nth_val] at this
    exact this
  have e : programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E (coins4 c) i).eval 0)
      (tapeClear (coins4 c) b.M b.D b.h) b.task =
      Engine.batch (tapeClear (coins4 c) b.M b.D b.h) (keyPrepare fun i => tapeClear (coins4 c) b.M b.D b.h (2944 + i)) (keyRest E) :=
    by
      have hkey : 2944 + 11544 ≤ size b.sid b.D := hp.key _
      unfold programIn
      rw [if_pos hkey]
      rfl
  obtain ⟨U, h1, h2, h3, hs⟩ := lead_path (p := P4) (key := b.task = .keygen)
    (Engine.Witness.complete (tapeClear (coins4 c) b.M b.D b.h) _ (keyRest E) (by rw [hκ]; exact ho)) (Engine.Witness.batch_ne_lock _ _ _)
  have e0 := Engine.Witness.clear_at (H := H) (E := E) (ω := coins4 c) b []
  have eU := Engine.Witness.clear_at (H := H) (E := E) (ω := coins4 c) b U
  rw [e] at e0 eU
  rw [hκ, keyRest_eq] at h3
  have p0 : Engine.Witness.Path (b.task = .keygen) ((sh4 H E c []).1.map (eval 0)) (sh4 H E c []).2 U := by
    have f0 := congrArg Prod.fst e0
    have s0 := congrArg Prod.snd e0
    simp only [Plan.run_nil] at f0 s0
    unfold sh4
    rw [f0, s0]
    exact h1
  have lU : (sh4 H E c U).1.map (eval 0) = _ := (congrArg Prod.fst eU).trans h3
  have pth : Engine.Witness.Path (p := P4) (b.task = .keygen) ((sh4 H E c U).1.map (eval 0)) (sh4 H E c U).2 [.echoed, .shown (rhoVec k)] := by
    rw [lU]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inl rfl⟩, trivial⟩
  let W : List (Event P4) := U ++ [.echoed, .shown (rhoVec k)]
  have h5 : (sh4 H E c W).1.map (eval 0) = .show (tVec E k (rhoVec k)) [] fun o' => .store (rhoOf (rhoVec k)) (tOf o') k.s1 := by
    unfold sh4; rw [(Engine.Witness.clear_append b U _).1]; unfold sh4 at lU; rw [lU]; rfl
  generalize hcW : (sh4 H E c W).1 = cW at h5
  obtain ⟨v, nt, cc, rfl⟩ : ∃ v nt cc, cW = .show v nt cc := by cases cW <;> first | exact ⟨_, _, _, rfl⟩ | cases h5
  simp only [Plan.map, Plan.show.injEq] at h5
  have h6 := congrFun h5.2.2 (v.map (eval 0))
  generalize hd : cc (v.map (eval 0)) = d at h6
  obtain ⟨rho, tt, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h6
  refine ⟨c, W, fun enc z sound => ?_⟩
  unfold run4
  refine Path.bind (begins sound) fun s ⟨kk, base, hb⟩ => ?_
  have F := frame4 (Γ := Γ) (H := H) (E := E) c rfl hb
  have Pl := plans4 (H := H) (E := E) c
  have hg : ∀ V', table4 c (.coin (.keygen, M4) V') = Ext.of 1 := fun _ => rfl
  have hT : Engine.Witness.four.T ≤ #(univ.filter fun i => (M4 i).isSome) := by decide
  have hf : 2 * Engine.Witness.four.f + 1 ≤ #(univ.filter fun i => (M4 i).isSome) := by decide
  have sh0 : Sh L4 (·.val) base Dh (heads4 z (table4 c) kk) [] (fun _ sd => sd = []) s := fun j hj => by
    obtain ⟨a, -, -, -, -, b', c', -⟩ := hb j hj
    exact ⟨[], by rw [a, ← b', ← c'], rfl⟩
  rw [show W = U ++ [.echoed, .shown (rhoVec k)] from rfl, movesAlong_append, List.append_assoc]
  refine ends_run_append (follow (σ := sig4) F Pl hg hT hf U [] p0 hs sh0) fun s₁ ⟨S₁, a₁, _⟩ => ?_
  refine ends_run_append (follow (σ := sig4) F Pl hg hT hf [.echoed, .shown (rhoVec k)] U pth
    (by simp [Simple]) (by simpa using a₁)) fun s₂ ⟨S₂, a₂, _⟩ => ?_
  have low : ∀ x ∈ v, x.natDegree ≤ Engine.Witness.four.f := by have := Pl.low W; rw [hcW] at this; exact this.1
  have hP (j : Party P4) : (polysOf (p := P4) (.show v nt cc : Plan Fq[X])).map (·.at j) = v.map (eval (point j)) := by
    simp only [polysOf, List.map_map]; exact List.map_congr_left fun x hx => Engine.Witness.coef_at (low x hx) j
  have h0 : (polysOf (p := P4) (.show v nt cc : Plan Fq[X])).map (· 0) = v.map (eval 0) := by
    simp only [polysOf, List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  rw [hcW]
  refine Path.imp (ev_show F (U := W) (S := S₂) (s := s₂) (by simpa [W] using a₂) sig4 hf _ (fun j o => (cc o).map (eval (point j))) fun j hj =>
    ⟨nt, (sh4 H E c W).2, by rw [Pl.at_ j hj, hcW, hP]; rfl⟩) fun s' ⟨sh, hd'⟩ => ⟨?_, ?_⟩
  · obtain ⟨_, e, -⟩ := sh 0 (by decide); exact ⟨_, e, F.party 0 (by decide)⟩
  rw [hd', h0, hd]
  refine ⟨⟨M4, (⟨Dh, heads4 z (table4 c) kk, W⟩ : Script P4 T4).push (.shown (v.map (eval 0))), rho, tt⟩, eval (point (0 : Party P4)) ∘ s1,
    List.mem_append_right _ (by simp [L4, Plan.map]), ?_⟩
  simp only [Plan.map, Plan.store.injEq] at h6
  rw [keyFinish_eq, h6.1, h6.2.1, h5.1]
  exact (key_run (rhoVec k) (fun o o' => (rhoOf o, tOf o')) (tVec E k)).symm
/-- Witness: on toy primitives at 3 of 4, a coordinator that knows the polynomials drives the real parties to store shares of a key. -/
theorem stores : ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)), ∀ (enc : Text P4 T4 → Bytes) (z : Seeds P4.N T4),
    (∀ i l, T4.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) →
    Ends z (table4 c) (fun s => ∃ j name v, (j, name, v) ∈ s.disk) (run4 H E Γ c V enc) := by
  obtain ⟨o, k, hk, ho⟩ := Engine.Witness.key_fits
  obtain ⟨c, V, h⟩ := stores_with (Γ := Γ) (H := H) (E := E) hk ho
  exact ⟨c, V, fun enc z s => Path.imp (h enc z s) fun _ ⟨_, name, v, e, _⟩ => ⟨0, name, v, e⟩⟩
theorem toy_link' {n : ℕ} {v : Prop} {d : Key} {z : Seeds n (toy v d)} (hz : z ∈ (dist (seeds (toy v d))).support) (i l : Fin n) :
    (z.link i l).1 = (z.link i l).2 := by
  simp only [seeds, dist_bind, dist_each, PMF.mem_support_bind_iff, dist_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, _, -, link, h, _, -, rfl⟩ := hz
  have := Ladder.each_support (Ladder.each_support h i) l
  obtain ⟨k, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (dist_map (fun k : Key => (k, k)) (sample (unif Key)) ▸ this)
  exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
/-- The witness on the seeds of the toy primitives, whose links are sound. -/
theorem stores_seeds : ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)), ∀ (enc : Text P4 T4 → Bytes),
    ∀ z ∈ (dist (seeds T4 (n := P4.N))).support,
    Ends z (table4 c) (fun s => ∃ j name v, (j, name, v) ∈ s.disk) (run4 H E Γ c V enc) := by
  obtain ⟨c, V, h⟩ := stores (Γ := Γ) (H := H) (E := E)
  exact ⟨c, V, fun enc z hz => h enc z fun i l => by
    have := toy_link' hz i l
    simp only [T4, toy, add_zero]; exact this⟩
/-- The witness on the real service: each path of the run on that table ends with a stored share. -/
theorem stores_real : ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)), ∀ (enc : Text P4 T4 → Bytes),
    ∀ z ∈ (dist (seeds T4 (n := P4.N))).support, ∀ b, ∀ r ∈ (lawWith (fun
      | .inl x, b => fixed (fun _ => ()) (service (Q := Empty) (R := Nil) P4.C False False z x b)
      | .inr x, b => PMF.pure (table4 c x, b) : (x : Service P4.N T4 ⊕ In P4 T4) → Book P4.N T4 → PMF (Two Service.Reply In.Out x × Book P4.N T4))
      (run4 H E Γ c V enc) b).support, ∃ j name v, (j, name, v) ∈ r.1.disk := by
  obtain ⟨c, V, h⟩ := stores_seeds (Γ := Γ) (H := H) (E := E)
  refine ⟨c, V, fun enc z hz b r hr => (Path.holds (Inv := fun _ => True) (fun x u _ _ y hy => ⟨?_, trivial⟩) (h enc z hz) trivial r hr).1⟩
  rcases x with x | x
  · exact leaves_fixed (real_answers z _ x u) y hy
  · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
end Gyre.Keyed.Witness



