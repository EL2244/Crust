import Ogive.Witness.Runs.Walk
/-! # Settings on any row, oracles that give zeros, and the steps on blocks -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_mem mem_unif ev_ite)
open Finset hiding image
set_option maxRecDepth 100000
variable {f : Form} {α β X Y : Type}

section
variable {Γ : Setting} (g : (z : Ora f Γ) → z.Ans)
@[simp] theorem ev_H (x : Point f Γ) : ev (α := no_index x.Ans) g (H x) = g (.inr (.inl x)) := rfl
@[simp] theorem ev_F (x : Keyed Γ) : ev (α := no_index x.Ans) g (F x : Code f _ _) = g (.inr (.inr x)) := rfl
@[simp] theorem ev_fips (y : Bytes) : ev g (fips y : Code f Γ _) = g (.inl y) := rfl
@[simp] theorem ev_oBind (p : Step f Γ α) (k : α → Step f Γ β) : ev g (p >>= k).run = (ev g p.run).bind fun a => ev g (k a).run := by
  show ev g (p.run >>= _) = _; rw [ev_bind]; cases ev g p.run <;> rfl
@[simp] theorem ev_elimM (p : Code f Γ (Option α)) (q : Code f Γ β) (k : α → Code f Γ β) :
    ev g (Option.elimM p q k) = (ev g p).elim (ev g q) fun a => ev g (k a) := by
  unfold Option.elimM; rw [ev_bind]; cases ev g p <;> rfl
@[simp] theorem ev_oPure (a : α) : ev g (pure a : Step f Γ α).run = some a := rfl
@[simp] theorem ev_oMap (k : α → β) (p : Step f Γ α) : ev g (k <$> p).run = (ev g p.run).map k := by
  rw [← bind_pure_comp, ev_oBind]; cases ev g p.run <;> rfl
@[simp] theorem ev_up (p : Code f Γ α) : ev g (up p).run = some (ev g p) := ev_bind g p _
@[simp] theorem ev_mk (p : Code f Γ (Option α)) : ev g (OptionT.mk p : Step f Γ α).run = ev g p := rfl
@[simp] theorem ev_need (o : Option α) : ev g (need o : Step f Γ α).run = o := rfl
@[simp] theorem ev_test (p : Prop) : ev g (test p : Step f Γ Unit).run = if p then some () else none := rfl
@[simp] theorem ev_orElse {σ : Type} (s : σ) (p : Step f Γ (α × σ)) : ev g (orElse s p) = (ev g p.run).elim (none, s) fun r => (some r.1, r.2) := ev_map ..
theorem ev_oEach {n : ℕ} {k : Fin n → Step f Γ α} {v : Fin n → α} (h : ∀ i, ev g (k i).run = some (v i)) : ev g (each n k).run = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim ..)
  | succ n ih => simp only [each, ev_oBind, h 0, ih fun i => h i.succ, Option.bind_some, ev_oPure]; exact congrArg some (Fin.cons_self_tail v)
theorem ev_mapM (l : List α) (k : α → Code f Γ β) : ev g (l.mapM k) = l.map fun a => ev g (k a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ev_bind, ev_pure, ih, List.map_cons]
end

/-- Samplers, with values that they can give: a zero piece, the nonce (0, y), a noise with its count, and two numbers E. -/
structure Source (y : Vec 6 ℤ) where
  (D : Draws) (coin : D.Coins) (ξ : D.Noise) (cnt : ℤ) (low high : ℕ)
  (piece : some 0 ∈ D.piece.support) (coins : coin ∈ D.coins.support) (nonce : D.nonce 0 coin = some (0, y)) (noise : some ξ ∈ D.noise.support)
  (count : ∀ c, D.count ξ (0, y) c 0 = cnt) (kit : low ∈ D.kit.support ∧ high ∈ D.kit.support) (enough : false ∈ D.noPad.support ∧ false ∈ D.noShift.support)
/-- A row, the second part of each nonce, the parties, the samplers and the cap. -/
structure Plan where (ρ : Row) (y : Vec 6 ℤ) (N T : ℕ) (team : Finset (Fin N)) (u : Fin N) (δ : Source y) (cap : ℕ)
def drawsAt (y : Vec 6 ℤ) : Draws :=
  ⟨pure (some 0), Unit, Unit, pure (), fun _ _ => some (0, y), pure (some ()), fun _ _ _ _ => 1, (fun b => if b then 3 else 0) <$> unif Bool,
    pure false, pure false, inferInstance, inferInstance⟩
def toyAt (y : Vec 6 ℤ) : Source y :=
  have p {β : Type} (a : β) : a ∈ (pure a : PMF β).support := (PMF.mem_support_pure_iff ..).2 rfl
  ⟨drawsAt y, (), (), 1, 0, 3, p _, p _, rfl, p _, fun _ => rfl,
    ⟨(PMF.mem_support_map_iff ..).2 ⟨false, mem_unif _, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨true, mem_unif _, rfl⟩⟩, p _, p _⟩
abbrev Plan.Γ (π : Plan) : Setting := ⟨π.ρ, π.δ.D, π.N, π.T, π.team, π.u, π.cap⟩
theorem mem_unless' {out : PMF Bool} (o : false ∈ out.support) {p : PMF β} {b : β} (h : b ∈ p.support) : some b ∈ (unless' out p).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨false, o, (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩⟩
variable {π : Plan}
def low (κ : (x : Keyed π.Γ) → x.Ans) : (z : Ora f π.Γ) → z.Ans
  | .inl _ => fine
  | .inr (.inl x) => match x with
    | .commit .. => (0, fun _ => some 0) | .shift .. => some 0
    | .stream _ _ G u => match u with
      | .nonce .. => π.δ.coin | .noise .. => some π.δ.ξ | .accept j => coins (if G = π.team then 1 else j)
      | .half .. | .link _ | .cover _ | .mate .. | .stage _ | .veil .. | .fill .. => 0
    | .pool .. | .token .. | .content .. | .list .. | .opened .. | .asked .. | .stage .. | .claim .. | .call .. | .begin .. | .chain ..
    | .blind .. | .mask .. | .across .. | .key .. | .start .. | .shows .. | .body .. | .slot .. => 0
  | .inr (.inr x) => κ x
variable (π) in
/-- The number E of kit n. -/
def number (n : ℕ) : ℕ := if n < 3 then π.δ.low else π.δ.high
def keyed : (x : Keyed π.Γ) → x.Ans
  | .number _ n => number π n
  | .tag .. | .gate .. | .pool .. | .seal .. | .link .. | .common .. | .mask .. | .piece .. => 0
abbrev zeros : (z : Ora f π.Γ) → z.Ans := low keyed
abbrev seen : (z : Ora f π.Γ) → z.Ans := low fun x => x.law.support_nonempty.some
theorem zeros_mem (z : Ora f π.Γ) : zeros z ∈ z.law.support := by
  have m : (0 : Resp) ∈ maskLaw.support := (PMF.mem_support_map_iff ..).2 ⟨0, mem_unif _, by funext i; simp [Rime.le]⟩
  rcases z with y | x | x
  · exact mem_unif _
  · cases x with
    | commit => exact (PMF.mem_support_bind_iff ..).2 ⟨0, mem_unif _, (PMF.mem_support_bind_iff ..).2
        ⟨_, mem_each fun _ => mem_unless' π.δ.enough.1 (mem_unif _), (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    | shift => exact mem_unless' π.δ.enough.2 ((PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, mem_unif _, by funext i; rfl⟩)
    | stream _ _ _ u => cases u with | nonce => exact π.δ.coins | noise => exact π.δ.noise | _ => exact mem_unif _
    | blind | mask => exact m
    | _ => exact mem_unif _
  · cases x with
    | number _ n => show number π n ∈ π.δ.D.kit.support; unfold number; split; exacts [π.δ.kit.1, π.δ.kit.2]
    | _ => exact mem_unif _
theorem gets_hashes {Q σ : Type} {R : Q → Type} {h : Rel (Two (Ora.Reply (f := f) (Γ := π.Γ)) R) σ} {s : σ}
    (e : ∀ z, h (.inl z) s (ev zeros z.answer, s)) (p : Code f π.Γ α) : Gets h (hashes p) s (ev seen p) s := by
  refine .lift ?_
  induction p with
  | ret a => rfl
  | draw q k ih => exact ⟨_, Rime.Live.Sign.any_mem q, ih _⟩
  | ask z k ih =>
    refine Walk.bind (a := seen z) (t := s) ?_ (ih _)
    rcases z with y | x | x
    exacts [.call (e _), .call (e _), rfl]

/-! ## Blocks of three -/
variable (π) in
/-- The part of a place, and the opened sum. -/
def Plan.part (f : Form) (p : Fin f.places) : π.ρ.Half := π.ρ.part f (fun g => if f.Holds p g then π.ρ.value (image 0 (0, π.y)) else 0) p
variable (π) in
def Plan.w (f : Form) : Vec 6 Fq := π.ρ.opened (f.add (π.part f))
def sent (p : Fin f.places) : Fin 64 → π.ρ.Half := below 3 fun _ => π.part f p
def total : Fin 64 → π.ρ.Wrap := below 3 fun _ => f.add (π.part f)
theorem add_nil : f.add (fun _ => (0 : π.ρ.Half)) = 0 := by cases f <;> simp [Form.add]
theorem total_eq : (fun j => f.add fun p => sent (π := π) p j) = total (f := f) := by
  funext j; by_cases c : j.val < 3 <;> simp [sent, total, below, c, add_nil]
theorem pads_nil (K : ℕ) : padsOf (Γ := π.Γ) K (fun _ => some 0) = some 0 := by simp [padsOf]; exact below_zero K
theorem ev_nonce (pid S toss j h) : ev zeros (nonce (f := f) (Γ := π.Γ) 0 pid S toss j h) = some (0, π.y) := π.δ.nonce
theorem ev_drawn (pid S toss j h) : ev zeros (drawn (f := f) (Γ := π.Γ) 0 pid S toss j h).run = some (π.ρ.value (image 0 (0, π.y))) := by
  have n : ev (α := Option π.δ.D.Noise) zeros (stream (f := f) (Γ := π.Γ) pid S h (.noise toss j)) = some π.δ.ξ := rfl
  have y := ev_nonce (f := f) (π := π) pid S toss j h
  by_cases e : f = .three <;> simp only [drawn, ev_oBind, ev_mk, y, Option.bind_some, e, if_true, if_false, ev_oPure, discard,
    Functor.mapConst, Function.comp]
  subst e; erw [ev_oMap, ev_mk, n]; rfl
variable (i : Fin π.N) (k : Keeper f π.Γ X Y) (pid : Hash) {P : Pool f π.Γ X}
theorem ev_commit (h : k.pools pid = some P) (hK : P.next = 0 ∧ 3 ≤ P.J) : ev zeros (commit 0 i k pid 0 3) =
    (some (0, sent P.p), (k.setPool pid { P with next := 3 }).setBlock (pid, 0) (some (.committed 3))) := by
  have v : ev zeros (each 64 fun t => each f.groups fun g => if t.val < 3 ∧ f.Holds P.p g then drawn (Γ := π.Γ) 0 pid P.S P.toss (0 + t) g else pure 0).run =
      some fun t g => if t.val < 3 ∧ f.Holds P.p g then π.ρ.value (image 0 (0, π.y)) else 0 :=
    ev_oEach _ fun t => ev_oEach _ fun g => by split_ifs; exacts [ev_drawn .., rfl]
  have c : 1 ≤ 3 ∧ 3 ≤ 64 ∧ P.next ≤ 0 ∧ 0 + 3 ≤ P.J := by omega
  simp only [commit, h, Option.filter, decide_eq_true c, if_true, Option.elim_some, ev_bind, ev_H, low, pads_nil, v, ev_pure, Pi.zero_apply]
  refine Prod.ext (congrArg (fun x => some (0, x)) (funext fun t => ?_)) rfl
  by_cases c : t.val < 3 <;> simp [sent, below, c, Plan.part]
theorem ev_open (h : k.pools pid = some P) (b : k.blocks (pid, 0) = some (.committed 3)) : ev zeros («open» i k pid 0 3 0 (total (f := f))) =
    (some 0, k.setBlock (pid, 0) (some (.opened 3 0 (total (f := f)) 0))) := by
  have t : total (f := f) (π := π) = below 3 (total (f := f)) := by funext j; by_cases c : j.val < 3 <;> simp [total, below, c]
  simp [«open», h, b, sdOf, low, keyed, ← t, ev_ite]; rfl
variable (π f) in
def att (pid : Hash) (j : ℕ) : Attempt := ⟨pid, j, 0, π.w f, 0⟩
variable (π f) in
def atts (pid : Hash) : List Attempt := [att f π pid 0, att f π pid 1, att f π pid 2]
theorem opened_total (t : Fin 64) (c : t.val < 3) : π.ρ.opened (total (f := f) t - f.add fun _ => 0) = π.w f := by
  rw [add_nil, sub_zero, total, below_lt _ c, Plan.w]
theorem ev_take (h : k.pools pid = some P) (z : P.toss = 0) (b : k.blocks (pid, 0) = some (.opened 3 0 (total (f := f)) 0)) :
    ev zeros (takeBlock k pid 0 3 0) = (some (), (k.setBlock (pid, 0) none).release (atts f π pid)) := by
  have e : (List.finRange 64).filter (·.val < 3) = [0, 1, 2] := by decide
  simp only [takeBlock, ev_orElse, ev_oBind, ev_need, h, b, Option.bind_some, ev_test, if_true]
  rw [ev_oEach zeros (v := fun _ => 0) fun l => by simp [low, pads_nil]]
  simp only [Option.bind_some, ev_oPure, Option.elim_some, Pi.zero_apply, e, List.map_cons, List.map_nil, z]
  erw [opened_total 0 (by decide)]; rfl
theorem ev_digest (κ pk m) : ev (low κ) (digest (fips (f := f) (Γ := π.Γ)) pk m) = mu₀ := rfl
theorem ev_listed (pk) (S : Seats f π.Γ) (w) : ev seen (listed pk (request pid S w 3) 0 0 (total (f := f)) 0) = (0, ⟨pid, mu₀, atts f π pid, ()⟩) := by
  have e : (List.finRange 64).take 3 = [0, 1, 2] := by decide
  simp only [listed, ev_bind, ev_each, ev_map, ev_H, low, pads_nil, Option.getD_some, ev_digest, ev_pure, Pi.zero_apply,
    show (request pid S w 3).places.length = 3 from rfl, e, List.map_cons, List.map_nil]
  erw [opened_total 0 (by decide)]; rfl
end Ogive.Witness.Runs
