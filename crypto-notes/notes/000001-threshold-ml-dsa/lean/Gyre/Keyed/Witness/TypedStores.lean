import Gyre.Keyed.Witness.TypedSteps
import Gyre.Keyed.Witness.Stores
/-! # Witness: at 3 of 4, the parties with typed inputs store a share of a key on the real service

The coordinator knows the dealers' polynomials, and all signatures pass. -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open Gyre.Keyed.Witness (Plans Simple polysOf lead_path P4 L4 M4 Dh coins4 coins4_of bat4 sh4 plc4 plans4 honest4)
section Follow
variable {p : Setup} {π : Primitives} {g : (x : In p π) → x.Out} {z : Seeds p.N π} {enc : Use × Digest → Bytes}
  {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable (L : List (Party p)) (σ : π.sig.Sig) (sh : List (Event p) → Plan Fq[X] × Bool)
/-- The moves of the coordinator for one event, and along a path. -/
def movesOf (U : List (Event p)) : Event p → List (Move p π)
  | .sums o => L.map fun j => .sums j.val o
  | .coin _ => L.map fun j => .coin j.val
  | .echoed => (L.map fun j => .vouch j.val) ++ L.map fun j => .pass j.val (sigs σ)
  | .shown _ => (L.map fun j => .release j.val) ++ L.map fun j => .take j.val (polysOf (sh U).1) (sigs σ)
  | _ => []
def movesAlong : List (Event p) → List (Event p) → List (Move p π)
  | _, [] => []
  | U, e :: V => movesOf L σ sh U e ++ movesAlong (U ++ [e]) V
variable {L σ sh} {plc : Party p → List (Event p) → Plan Fq × Bool}
theorem show_polys (Pl : Plans L plc sh) {U v note k} (hc : (sh U).1 = .show v note k) :
    (∀ j : Party p, (polysOf (p := p) (.show v note k : Plan Fq[X])).map (·.at j) = v.map (eval (point j))) ∧
      (polysOf (p := p) (.show v note k : Plan Fq[X])).map (· 0) = v.map (eval 0) := by
  have low : ∀ x ∈ v, x.natDegree ≤ p.f := by have := Pl.low U; rw [hc] at this; exact this.1
  simp only [polysOf, List.map_map]
  exact ⟨fun j => List.map_congr_left fun x hx => Engine.Witness.coef_at (low x hx) j, List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x⟩
theorem follow (nd : L.Nodup) (Pl : Plans L plc sh) {γ : Ext Fq} (hT : p.T ≤ #p.Cᶜ) (hf : 2 * p.f + 1 ≤ #p.Cᶜ) (V U : List (Event p))
    (hP : Engine.Witness.Path False ((sh U).1.map (eval 0)) (sh U).2 V) (hV : ∀ e ∈ V, Simple γ e) :
    ∃ n, ∀ {π : Primitives} {g : (x : In p π) → x.Out} {z enc mat Γ σ s}, (∀ vk m s, π.checks vk m s) → (∀ d, g (.coin d) = γ) → At Γ H E plc L U s →
      Leads g z enc mat Γ H E (movesAlong L σ sh U V) s fun t => At Γ H E plc L (U ++ V) t ∧ Adds (fun _ => False) n s t := by
  induction V generalizing U with
  | nil => exact ⟨0, fun _ _ hs => .nil ⟨by simpa using hs, ⟨[], by simp, by simp⟩, rfl, le_rfl⟩⟩
  | cons e V ih =>
    obtain ⟨n, ih⟩ := ih (U ++ [e]) (by simpa only [Pl.snoc, Plan.after_map] using hP.2) fun x hx => hV x (.tail _ hx)
    suffices h : ∃ m, ∀ {π : Primitives} {g : (x : In p π) → x.Out} {z enc mat Γ σ s}, (∀ vk m s, π.checks vk m s) → (∀ d, g (.coin d) = γ) →
        At Γ H E plc L U s → Leads g z enc mat Γ H E (movesOf L σ sh U e) s fun t => At Γ H E plc L (U ++ [e]) t ∧ Adds (fun _ => False) m s t by
      obtain ⟨m, h⟩ := h
      exact ⟨m + n, fun all hg hs => .append (h all hg hs) fun _ a => (ih all hg a.1).imp fun _ b => ⟨by simpa using b.1, a.2.trans b.2⟩⟩
    have fit := hP.1
    have he := hV e (.head _)
    generalize hc : (sh U).1 = c at fit
    cases e with
    | sums o =>
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      obtain ⟨rfl, -⟩ := Plan.sum.inj e1
      exact ⟨0, fun _ _ hs => ev_sums nd hs _ fun j hj => ⟨_, _, _, by rw [Pl.at_ j hj, hc]; rfl, by simp⟩⟩
    | coin r =>
      obtain rfl : r = γ := he
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      exact ⟨0, fun _ hg hs => ev_coin nd hg hs fun j hj => ⟨_, _, by rw [Pl.at_ j hj, hc]; rfl⟩⟩
    | echoed =>
      obtain ⟨k, e1⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      exact ⟨0, fun all _ hs => ev_echo nd all hT _ hs fun j hj => ⟨_, _, by rw [Pl.at_ j hj, hc]; rfl⟩⟩
    | shown o =>
      obtain ⟨nt, k, e1, no⟩ := fit
      cases c <;> simp only [Plan.map, reduceCtorEq] at e1
      rename_i v note k'
      obtain ⟨rfl, -, rfl⟩ := Plan.show.inj e1
      obtain ⟨hP, h0⟩ := show_polys Pl hc
      refine ⟨L.length * (note.length + 1), fun all _ hs => ?_⟩
      simp only [movesOf, hc]
      refine (ev_show nd all hf _ hs _ note (sh U).2 (fun j o => (k' o).map (eval (point j))) (fun j hj => by rw [Pl.at_ j hj, hc, hP]; rfl)
        fun j hj rho t s1 _ e => ?_).imp fun _ h => ⟨h0 ▸ h.1, h.2.1⟩
      rw [h0] at e
      have no := no.resolve_left id
      dsimp only at no e
      generalize k' _ = d at no e
      cases d <;> first | exact no _ _ _ rfl | cases e
    | _ => exact he.elim
/-- The courier approves nothing and opens nothing. -/
theorem courier_quiet {S} (z₀ δ) (keys) : ∀ r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E keys)) (courier enc z₀ δ keys)
    (⟨∅, none, [], [], [], [], false⟩, .empty)).support, r.2.1.approved = [] ∧ r.2.1.first = [] ∧ r.2.1.disk = [] := by
  let ok : In p π ⊕ Move p π → Prop := fun | .inl _ | .inr (.link ..) | .inr (.record _) | .inr (.start ..) | .inr (.deal ..) | .inr (.test ..) => True | _ => False
  have ord {x : Move p π} (h : ok (.inr x)) : Path ok (fun _ _ => True) (fun _ => True) (order x) := ⟨h, fun _ _ => trivial⟩
  have qry (x : In p π) : Path ok (fun _ _ => True) (fun _ => True) (query x) := ⟨trivial, fun _ _ => trivial⟩
  have path : Path ok (fun _ _ => True) (fun _ => True) (courier enc z₀ δ keys) := by
    refine (Path.each' fun i => ?_).bind fun _ _ => (ord trivial).bind fun _ _ => (Path.each' fun _ => ord trivial).bind fun _ _ =>
      (Path.each' fun _ => ord trivial).bind fun _ _ => (qry _).bind fun _ _ => (qry _).bind fun _ _ =>
      (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun _ => ord trivial).bind fun _ _ => trivial
    · split; exacts [(qry _).bind fun _ _ => Path.closed _, (ord trivial).map fun _ _ => trivial]
    · cases Sent.head _; exacts [trivial, (qry _).bind fun _ _ => qry _]
  have dr (mv) (h : ok (.inr mv)) (s : State p π) (hu : s.approved = [] ∧ s.first = [] ∧ s.disk = []) :
      Leaves (fun a => a.2.approved = [] ∧ a.2.first = [] ∧ a.2.disk = []) (drive enc mat Γ H E keys mv s) := by
    have st (c n x b) : Leaves (fun a => a.2.approved = [] ∧ a.2.first = [] ∧ a.2.disk = []) (step enc mat Γ H E c n x b mv s) := by
      unfold step
      generalize place Γ H E x = pl
      obtain ⟨pl, locked⟩ := pl
      cases mv <;> first | exact h.elim | skip
      case test => dsimp only; split; exacts [hu, lv_map _ fun _ => hu]
      all_goals dsimp only; split <;> exact hu
    unfold drive
    split
    · split; exacts [lv_map _ fun _ => hu, hu]
    · split; exacts [lv_map _ fun _ => hu, hu]
    · exact h.elim
    · exact h.elim
    · refine lv_seq _ fun _ => ?_
      dsimp only; split
      · split; exact hu; exact lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => hu
      · exact hu
    · exact h.elim
    · exact h.elim
    · exact lv_map _ fun _ => hu
    · cases Proc.batch _; exacts [hu, st ..]
    · exact hu
  refine fun r hr => (Path.holds (Inv := fun u : State p π × Book p.N π => u.1.approved = [] ∧ u.1.first = [] ∧ u.1.disk = [])
    (fun x u hx hu y hy => ⟨trivial, ?_⟩) path ⟨rfl, rfl, rfl⟩ r hr).2
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine (Sure.and (P := fun _ _ => True) (Q := fun a => a.2.approved = [] ∧ a.2.first = [] ∧ a.2.disk = []) (fun _ _ => trivial) ?_ w hw).2
  rcases x with x | x
  · cases x <;> first | exact hu | exact lv_map _ fun _ => hu
  · exact dr x hx _ hu
end Follow

variable {π : Primitives} {z z₀ : Seeds P4.N π} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- The table: streams that give the polynomials `c`, every challenge 1, and all else 0. -/
def tableT (c : Party P4 → Rows P4 (Engine.Poly P4)) : (x : In P4 π) → x.Out
  | .stream _ _ i l => inlay P4.rows (fun t => (c i t).at l) 0
  | .coin _ => Ext.of 1
  | .mask .. | .half .. | .tagKey .. | .tag .. | .kappa .. | .hash _ | .nonce .. | .pad .. => 0
theorem stands {c task M K j} {x : Proc P4 π} (hM : listed M = honest P4) (hj : j ∈ L4) (T : Tested False (tableT c) z task M K 0 x j) (F : Fresh x) :
    ∃ b V, Stands Γ H E (plc4 H E c) [] j x b V := by
  have hC (l) : (M l).isSome ↔ l ∉ P4.C := by
    have := congrArg Option.isSome (congrFun hM l); simp only [listed, honest, Option.isSome_map] at this; rw [this]; split <;> simp [*]
  obtain ⟨sn, pt⟩ := (if_pos fun _ _ _ => rfl).mp T.2.2
  obtain ⟨hl, V, hV⟩ := F.2 sn
  refine ⟨_, _, T.1, T.2.1.1, hC, hV, rfl, hl, fun W => ?_⟩
  have hr : rows .keygen M = P4.rows := by unfold rows; rw [hM]; decide
  have kk : Engine.Witness.Keyed gyre H E (coins4 c) (bat4 c).task {j} (⟨[], [], [], [], []⟩ : Engine.State P4) := fun _ _ _ e => by cases e
  have nd := (Engine.Witness.node_at (bat4 c) gyreGood kk (mem_singleton_self j) W).1
  unfold plc4 sh4
  rw [← nd]
  simp only [Proc.plan, node, F.1, hr, Job.task, program]
  rw [show (bat4 c).D = P4.Cᶜ from rfl, show size (bat4 c).sid P4.Cᶜ = P4.rows * (#P4.Cᶜ - P4.f) from
    (by decide : size ((.keygen, M4) : Sid P4) P4.Cᶜ = _)]
  congr 3
  refine funext fun y => sum_congr rfl fun i hi => ?_
  have hi' : i ∈ Dh := honest4 ▸ hi
  rw [pt i (mem_compl.1 hi)]
  congr 2
  funext t
  have e : polys (tableT c) task M i (K i) t = c i t := by
    have s (l) : stream (tableT c) task M i (K i) l t = (c i t).at l := by
      show spread _ (inlay _ _ 0) t = _
      rw [hr, Gyre.Keyed.Witness.spread_inlay _ le_rfl (by decide) _ fun t a b => by omega]
    simp only [polys, s, hM]
    exact Gyre.Keyed.Witness.through_at Engine.Witness.roomy_four.1 (by decide) i _
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, e, pointsOf, bat4, Engine.Witness.whole, show i ∈ Engine.Witness.honest P4 from hi, if_true, header,
    Option.bind_some, Option.elim_some, coins4_of c i hi']
  rw [show rowsOf (Task.keygen, M4) = P4.rows by decide, trim, if_neg (by omega)]
variable (H E) in
/-- The coordinator's moves after the test: the path `V`, and the last opening. -/
def closing (σ : π.sig.Sig) (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)) : List (Move P4 π) :=
  movesAlong L4 σ (sh4 H E c) [] V ++ movesOf L4 σ (sh4 H E c) V (.shown [])
variable (enc H E) in
/-- The courier, the coordinator's moves, and then `k`. -/
def storer (z₀ : Seeds P4.N π) (σ : π.sig.Sig) (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4))
    (k : Outside P4 π (Digest × Bytes × Sig)) : Adversary P4 π := fun keys =>
  courier enc z₀ 0 keys >>= fun _ => orders (closing H E σ c V) >>= fun _ => k
/-- Party 0 holds a share, all shares are of the key, no party has approved a message, and the openings are few. -/
def Stored (key : Rho × Vec 6 Fq) (n : ℕ) (s : State P4 π) : Prop :=
  (∃ x ∈ s.procs[0]?, x.party = 0) ∧ (∃ u ∈ s.disk, u.party = 0) ∧ (∀ u ∈ s.disk, (u.rho, u.t) = key) ∧ s.approved = [] ∧ load s ≤ n
theorem stores_then {κ : KeyTape Fq} {o k} (hk : (keyPrepare κ).run = (o, some k)) (ho : (o.map List.length).sum ≤ 16 ^ 6) :
    ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)) (n : ℕ), ∀ {π : Primitives} {z z₀ : Seeds P4.N π} {enc mat Γ σ},
      (∀ vk m s, π.checks vk m s) → Sound z → Sound z₀ → Apart z₀ z.public → ∀ {f} {Q : _ → Prop},
      (∀ u : State P4 π × Book P4.N π, Stored (keyFinish E k).run.2 n u.1 →
        ∀ r ∈ (lawWith (under (host False (tableT c) z) (answer enc mat Γ H E z.public)) f u).support, Q r) →
      ∀ r ∈ (lawWith (under (host False (tableT c) z) (answer enc mat Γ H E z.public)) (storer enc H E z₀ σ c V f z.public)
        (⟨∅, none, [], [], [], [], false⟩, .empty)).support, Q r := by
  have hp := Engine.Witness.roomy_four
  obtain ⟨c, hc⟩ := Engine.Witness.realize hp.ok.1 fun y => nth κ (y - 2944)
  set b := bat4 c
  have hκ : (keyPrepare fun i => tapeClear (coins4 c) b.M b.D b.h (2944 + i)).run = (o, some k) := by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hk
    have := hc (coins4 c) .keygen M4 (fun i hi => coins4_of c i (honest4 ▸ hi)) (2944 + i) (lt_of_lt_of_le (by have := i.2; omega) (hp.key _))
    rwa [Nat.add_sub_cancel_left, nth_val] at this
  have e : programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E (coins4 c) i).eval 0) (tapeClear (coins4 c) b.M b.D b.h) b.task =
      Engine.batch (tapeClear (coins4 c) b.M b.D b.h) (keyPrepare fun i => tapeClear (coins4 c) b.M b.D b.h (2944 + i)) (keyRest E) := by
    have hkey : 2944 + 11544 ≤ size b.sid b.D := hp.key _
    unfold programIn; rw [if_pos hkey]; rfl
  obtain ⟨U, h1, h2, h3, hs⟩ := lead_path (p := P4) (key := False)
    (Engine.Witness.complete (tapeClear (coins4 c) b.M b.D b.h) _ (keyRest E) (by rw [hκ]; exact ho)) (Engine.Witness.batch_ne_lock _ _ _)
  have e0 := Engine.Witness.clear_at (H := H) (E := E) (ω := coins4 c) b []
  have eU := Engine.Witness.clear_at (H := H) (E := E) (ω := coins4 c) b U
  rw [e] at e0 eU
  rw [hκ, keyRest_eq] at h3
  have p0 : Engine.Witness.Path False ((sh4 H E c []).1.map (eval 0)) (sh4 H E c []).2 U := by
    have f0 := congrArg Prod.fst e0
    have s0 := congrArg Prod.snd e0
    simp only [Plan.run_nil] at f0 s0
    unfold sh4; rw [f0, s0]; exact h1
  have lU : (sh4 H E c U).1.map (eval 0) = _ := (congrArg Prod.fst eU).trans h3
  have pth : Engine.Witness.Path (p := P4) False ((sh4 H E c U).1.map (eval 0)) (sh4 H E c U).2 [.echoed, .shown (rhoVec k)] := by
    rw [lU]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inr fun _ _ _ e => by cases e⟩, trivial⟩
  let W : List (Event P4) := U ++ [.echoed, .shown (rhoVec k)]
  have h5 : (sh4 H E c W).1.map (eval 0) = .show (tVec E k (rhoVec k)) [] fun o' => .store (rhoOf (rhoVec k)) (tOf o') k.s1 := by
    unfold sh4; rw [(Engine.Witness.clear_append b U _).1]; unfold sh4 at lU; rw [lU]; rfl
  generalize hcW : (sh4 H E c W).1 = cW at h5
  obtain ⟨v, nt, cc, rfl⟩ : ∃ v nt cc, cW = .show v nt cc := by cases cW <;> first | exact ⟨_, _, _, rfl⟩ | cases h5
  simp only [Plan.map, Plan.show.injEq] at h5
  have h6 := congrFun h5.2.2 (v.map (eval 0))
  generalize hd : cc (v.map (eval 0)) = d at h6
  obtain ⟨rho, tt, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h6
  have key : (rho, tt) = (keyFinish E k).run.2 := by
    simp only [Plan.map, Plan.store.injEq] at h6
    rw [keyFinish_eq, h6.1, h6.2.1, h5.1]
    exact (Gyre.Keyed.Witness.key_run (rhoVec k) (fun o o' => (rhoOf o, tOf o')) (tVec E k)).symm
  have Pl := plans4 (H := H) (E := E) c
  have nd : L4.Nodup := by decide
  obtain ⟨n₁, f₁⟩ := follow (H := H) (E := E) nd Pl (by decide) (by decide) U [] p0 hs
  obtain ⟨n₂, f₂⟩ := follow (H := H) (E := E) (γ := .of 1) nd Pl (by decide) (by decide) [.echoed, .shown (rhoVec k)] U pth (by simp [Simple])
  obtain ⟨hP, h0⟩ := show_polys Pl hcW
  refine ⟨c, W, n₁ + n₂ + L4.length * (nt.length + 1), fun {π z z₀ enc mat Γ σ} all hz hz₀ ha f Q hf r hr => ?_⟩
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨q1, q2, q3⟩ := courier_quiet z₀ 0 _ y hy
  have start : At Γ H E (plc4 H E c) L4 [] y.2.1 := courierWith_runs (Q := fun y => At Γ H E (plc4 H E c) L4 [] y.2.1) tidy_four hz hz₀ ha
    (fun _ _ γ => ⟨by simpa [Pi.zero_def] using total_balanced (p := P4) γ 0 0, fun _ => rfl⟩) (k := pure (0, [], ⟨[], 0, fun _ => false⟩))
    (fun u _ rc ⟨task, M, K, hM, h⟩ r hr => by
      cases mem_lawWith_pure.1 hr
      exact ⟨rc, fun j hj => let ⟨x, e, T, F⟩ := h j (by revert j; decide); ⟨x, e, stands hM hj T F⟩⟩) y hy
  have app : closing H E σ c W = movesAlong L4 σ (sh4 H E c) [] U ++ (movesAlong L4 σ (sh4 H E c) U [.echoed, .shown (rhoVec k)] ++
      ((L4.map fun j => .release j.val) ++ L4.map fun j => .take j.val (polysOf (.show v nt cc)) (sigs σ))) := by
    have (V U W : List (Event P4)) : movesAlong L4 σ (sh4 H E c) U (V ++ W) = movesAlong L4 σ (sh4 H E c) U V ++ movesAlong L4 σ (sh4 H E c) (U ++ V) W := by
      induction V generalizing U <;> simp [movesAlong, *]
    simp only [closing, movesOf, hcW]; rw [this, List.append_assoc]; rfl
  rw [app] at hu
  refine hf u.2 (Leads.append (f₁ all (fun _ => rfl) start) (fun s₁ a₁ => .append (f₂ all (fun _ => rfl) a₁.1) fun s₂ a₂ =>
    (ev_show nd all (by decide) σ a₂.1 _ nt (sh4 H E c W).2 (fun j o => (cc o).map (eval (point j))) (W := fun u => (u.rho, u.t) = (keyFinish E k).run.2)
      (fun j hj => by rw [Pl.at_ j hj, hcW, hP]; rfl) fun j hj _ _ _ _ e => by rw [h0, hd] at e; cases e; exact key).imp fun s₃ a₃ => ?_) _ u hu) r hr
  obtain ⟨⟨w₁, d₁, m₁⟩, b₁, l₁⟩ := a₁.2; obtain ⟨⟨w₂, d₂, m₂⟩, b₂, l₂⟩ := a₂.2; obtain ⟨⟨w₃, d₃, m₃⟩, b₃, l₃⟩ := a₃.2.1
  refine ⟨?_, a₃.2.2 (fun j _ => by rw [h0, hd]; exact ⟨_, _, _, rfl⟩) 0 (by decide), fun u hu => ?_, by rw [b₃, b₂, b₁, q1], ?_⟩
  · obtain ⟨x, e, _, _, h⟩ := a₃.1.2 0 (by decide); exact ⟨x, e, h.1⟩
  · simp only [d₃, d₂, d₁, q3, List.mem_append, List.not_mem_nil, false_or] at hu
    exact hu.elim (fun h => h.elim (fun h => (m₁ u h).elim) fun h => (m₂ u h).elim) (m₃ u)
  · have : load y.2.1 = 0 := by simp [load, q2]
    omega
/-- Witness: at 3 of 4, for any suite, on the real service with signatures that always pass and on one chosen table, each run of one adversary
ends with a stored share. -/
theorem stores : ∃ (c : Party P4 → Rows P4 (Engine.Poly P4)) (V : List (Event P4)), ∀ enc mat Γ, ∀ z ∈ (dist (seeds toy)).support,
    Apart (toyKeys P4.N) z.public → Sure False (tableT c) z
      (served enc mat Γ H E (storer enc H E (toyKeys P4.N) () c V (pure (0, [], ⟨[], 0, fun _ => false⟩))) z.public) .empty fun o _ => o.2.disk ≠ [] := by
  obtain ⟨o, k, hk, ho⟩ := Engine.Witness.key_fits
  obtain ⟨c, V, n, h⟩ := stores_then (H := H) (E := E) hk ho
  refine ⟨c, V, fun enc mat Γ z hz ha r₀ hr₀ => ?_⟩
  rw [served, lawWith_serve] at hr₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₀
  refine h (fun _ _ _ => trivial) (toy_perfect.sound hz) ⟨(toy_sound _).1, (toy_sound _).2⟩ ha (Q := fun r => r.2.1.disk ≠ []) (fun u s r hr => ?_) r hr
  cases mem_lawWith_pure.1 hr
  obtain ⟨_, hu, -⟩ := s.2.1
  exact List.ne_nil_of_mem hu
end Gyre.Keyed.Typed.Witness
