import MoulinUnaided.Proof.Whole.Channels.KeyCount
import MoulinUnaided.Whole.Pairwise.Hosts
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ σ ι Q Q' D : Type} {R : Q → Type} {w v : Q → ℕ} {n m : ℕ}

theorem wt_sum {j : ℕ} {p : Fin j → Coin.Prog Q R β} {c : Fin j → ℕ} (h : ∀ i, Wt w (p i) (c i)) : Wt w (each j p) (∑ i, c i) := by
  induction j with
  | zero => trivial
  | succ j ih => exact (h 0).then (fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => trivial) (by rw [Fin.sum_univ_succ]; omega)
theorem wt_on {P : Finset (Party G)} {k : ℕ} {p : Party G → Coin.Prog Q R β} (hP : #P ≤ k) (h : ∀ i, Wt w (p i) n)
    (h0 : ∀ i ∉ P, Wt w (p i) 0) : Wt w (family p) (k * n) := by
  refine ((wt_sum (c := fun i => if (Fintype.equivFin (Party G)).symm i ∈ P then n else 0) fun i => ?_).map _).mono ?_
  · split_ifs with hi
    exacts [h _, h0 _ hi]
  · rw [Equiv.sum_comp (Fintype.equivFin (Party G)).symm fun i => if i ∈ P then n else 0, sum_ite_mem, univ_inter, sum_const,
      smul_eq_mul]
    exact Nat.mul_le_mul_right n hP
theorem wt_guard {P : Finset (Party G)} {k : ℕ} {c : Party G → Prop} {_ : ∀ i, Decidable (c i)} {p : Party G → Coin.Prog Q R β}
    {d : Party G → β} (hP : #P ≤ k) (hc : ∀ i, c i → i ∈ P) (h : ∀ i, Wt w (p i) n) :
    Wt w (family fun i => if c i then p i else pure (d i)) (k * n) :=
  wt_on hP (fun i => .ite (h i) trivial) fun i hi => by rw [if_neg fun e => hi (hc i e)]; trivial
theorem senders_sub (t : Moulin.Engine.Task G) (n : Title) : senders t n ⊆ t.old ∪ t.new := by
  rcases n with e | e <;> cases e <;> simp [senders, Echo.senders]
theorem testers_sub (t : Moulin.Engine.Task G) (n : Title) : testers t n ⊆ t.old ∪ t.new := by
  rcases n with e | e <;> cases e <;> simp [testers]

variable {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem} {nb : ℕ} {f : Prf G T}
def cost : Svc N T → ℕ | .pair .. => 2 | .agree .. | .lose | .read _ | .bind .. => 0 | _ => 1
theorem wt_vault (level tab) (y : Svc N T) (u : Vault N T) : Wt (fun _ => 1) (vault f level tab y u) (cost y) := by
  have op (a c x) : Wt (fun _ => 1) (opened f level tab a c x) 1 := by unfold opened; split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  have va (h x) : Wt (fun _ => 1) (u.value f h x) 1 := by
    unfold Vault.value; cases u.key h; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  cases y
  case pair =>
    simp only [vault]; split
    exacts [.ite trivial (.ite trivial ⟨one_le_two, fun _ => (op ..).last⟩), trivial]
  case pairC =>
    simp only [vault]; split
    exacts [(op ..).last, trivial]
  case outside => exact (op ..).map _
  case eval => exact (va ..).map _
  case test => exact .ite trivial ((va ..).map _)
  all_goals trivial
def heft (a s : ℕ) : Low B N → ℕ | .aim _ | .go .. => a | .svc y => s * cost y | _ => 0
def upTo (k : ℕ) (text : Bool) : ℕ := 4 * k + if text then 2 * k ^ 2 else 0
def most (text : Bool) : ℕ := upTo 256 text
theorem most_false : most false = 1024 := rfl
theorem most_true : most true = 132096 := by norm_num [most, upTo]
variable {a s k : ℕ} {text : Bool} {pk : Host N → Bytes} {tab : Slot N → Bytes}
theorem wt_pairs {P d} {p : Party G → Party G → Lay B N β} (hP : #P ≤ k) (h : ∀ i j, Wt (heft a s) (p i j) n) :
    Wt (heft a s) (pairs P d p) (k * (k * n)) :=
  wt_on hP (fun _ => wt_guard hP (fun _ e => (mem_sdiff.1 e.2.2).1) fun _ => h ..) fun i hi =>
    (Wt.seats (n := 0) fun _ => by rw [if_neg fun e => hi (mem_sdiff.1 e.2.1).1]; trivial).mono (by simp)
theorem wt_one {y : Svc N T} (h : cost y ≤ 1) : Wt (heft (B := B) a s) (svc y) s :=
  .call (by simpa [heft] using Nat.mul_le_mul_left s h)
theorem wt_adds (x e y u r done) (hk : #(e.task.old ∪ e.task.new) ≤ k) :
    Wt (heft (B := B) a s) (adds K text tab x e y u r done) (s * (2 * k + if text then 2 * k ^ 2 else 0)) := by
  have ho : #e.task.old ≤ k := (card_le_card subset_union_left).trans hk
  unfold adds
  dsimp only
  split
  · trivial
  · refine Wt.then (n := k * s) (m := k * s) (wt_guard hk (fun _ h => testers_sub _ _ (mem_of_mem_erase h)) fun _ => wt_one le_rfl)
      (fun _ => .last (wt_guard hk (fun _ h => mem_union_right _ (mem_sdiff.1 (mem_of_mem_erase h.2.2)).1) fun _ => ?_)) (by nlinarith [Nat.zero_le (s * if text then 2 * k ^ 2 else 0)])
    cases text
    · exact (wt_one le_rfl).last
    · exact ⟨Nat.zero_le _, fun _ => (wt_one le_rfl).last⟩
  · cases text
    · trivial
    refine Wt.then (n := k * (k * (s + s))) (m := 0) (wt_pairs ho fun _ _ => ?_) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (by rw [if_pos rfl]; nlinarith [Nat.zero_le (s * k)])
    exact Wt.bind (wt_one le_rfl) fun _ => (wt_one le_rfl).last
  · cases text
    · trivial
    exact Wt.then (n := k * (k * s)) (m := 0) (wt_pairs ho fun _ _ => wt_one le_rfl) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (by rw [if_pos rfl]; nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * k ^ 2)])
  · trivial
theorem quiet_adds {v : Q₀ → ℕ} (x e y u r done) :
    Pads.Makes (fun y : Low B N => (match y with | .ora x => v x | _ => 0) = 0) (adds K text tab x e y u r done) := by
  unfold adds
  repeat' first
    | with_reducible refine Pads.Makes.allM (fun _ => ?_) _ | with_reducible refine Pads.Makes.family fun _ => ?_
    | (show Pads.Makes _ (pairs ..); unfold pairs) | with_reducible refine Pads.Makes.map _ ?_
    | with_reducible refine Pads.Makes.bind ?_ fun _ => ?_ | with_reducible refine Pads.Makes.ite ?_ ?_ | exact True.intro
    | exact Pads.Makes.call rfl | split | dsimp only
theorem quiet_layer {v : Q₀ → ℕ} (x : Up B N) (hx : ¬ x.isOra) (u : Notes N T) :
    Pads.Makes (fun y : Low B N => (match y with | .ora x => v x | _ => 0) = 0) (layer K nb text pk tab x u) := by
  cases x
  case ora => exact absurd rfl hx
  all_goals simp only [layer, moves]
  all_goals repeat' first
    | with_reducible exact quiet_adds ..
    | with_reducible refine Pads.Makes.allM (fun _ => ?_) _ | with_reducible refine Pads.Makes.family fun _ => ?_
    | (show Pads.Makes _ (pairs ..); unfold pairs) | with_reducible refine Pads.Makes.map _ ?_
    | with_reducible refine Pads.Makes.bind ?_ fun _ => ?_ | with_reducible refine Pads.Makes.ite ?_ ?_ | exact True.intro
    | exact Pads.Makes.call rfl | split | dsimp only
attribute [local irreducible] adds family pairs
theorem wt_moves (x b e u) (hk : #(b.task.old ∪ b.task.new) ≤ k) :
    Wt (heft (B := B) a s) (moves K text pk tab x b e u) (a + s * upTo k text) := by
  have sum : s * upTo k text = k * s + k * s + s * (2 * k + if text then 2 * k ^ 2 else 0) := by unfold upTo; ring
  generalize hc : s * (2 * k + if text then 2 * k ^ 2 else 0) = c at sum
  have add (x y u r done) : Wt (heft (B := B) a s) (adds K text tab x b y u r done) c := hc ▸ wt_adds _ _ _ _ _ _ hk
  have go (y) : Wt (heft a s) (Coin.call (Low.go x y) >>= fun r => adds K text tab x b e u r.1 r.2) (a + c) :=
    (Wt.call le_rfl).bind fun _ => add ..
  rw [sum]
  unfold moves
  dsimp only
  split
  · exact .ite ((go _).mono (by omega)) (.pure _)
  · refine .ite (.pure _) (Wt.bind (.call le_rfl) fun _ => .ite (.pure _) (Wt.then (n := k * (s * 2)) (m := c)
      (wt_on hk (fun _ => ?_) fun _ hi => ?_) (fun _ => add ..) (by nlinarith)))
    · split
      · exact .call le_rfl
      · split
        exacts [(wt_one le_rfl).mono (by omega), trivial]
      · trivial
    · rw [if_neg fun h => hi h.2.1]; trivial
  · next n d y rid _ _ =>
    have rest : Wt (heft a s) (do
        let y ← family fun i => if n = .inl .one ∧ b.seat ∈ b.task.new ∧ i ∈ (b.task.old \ G.C).erase b.seat then do
          pure (e.seals i - (← svc (.eval (u.key (.inl rid) b.seat i) (.encryption rid i b.seat))) -
            (← if text then Coin.call (Low.sealed d i b.seat) else pure 0)) else pure (e.opened n b.task b.seat i)
        let (r, done) ← Coin.call (Low.go x (∑ i, y i)); adds K text tab x b e u r done) (k * s + (a + c)) := by
      refine Wt.bind (wt_guard hk (fun _ h => mem_union_left _ (mem_sdiff.1 (mem_of_mem_erase h.2.2)).1) fun _ =>
        Wt.bind (m := 0) (wt_one le_rfl) fun _ => ?_) fun _ => go _
      cases text
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    refine Wt.then (n := k * s) (m := k * s + (a + c)) ((Wt.allM (fun _ => wt_one le_rfl) _).mono
      (Nat.mul_le_mul_right s ?_)) (fun _ => .ite (.pure _) (.ite ?_ rest)) (by omega)
    · rw [length_sort]
      exact (card_le_card ((erase_subset ..).trans (senders_sub ..))).trans hk
    refine Wt.then (n := G.n * 0) (.seats fun _ => .ite ⟨le_rfl, fun _ => ?_⟩ (.pure _)) (fun _ => .ite ?_ rest) (by omega)
    · exact .ite (.call le_rfl) (.pure _)
    · exact Wt.then (n := k * (k * 0)) (wt_pairs hk fun _ _ => .call le_rfl) (fun _ => rest) (by simp)
  · trivial
  · exact (go _).mono (by omega)
theorem wt_layer (x : Up B N) (hx : ¬ x.isOra) (u : Notes N T) :
    Wt (heft a s) (layer K nb text pk tab x u) (2 * a + s * most text) := by
  cases x with
  | ora => exact absurd rfl hx
  | key => exact .map _ (.call (Nat.zero_le _))
  | seat => exact .map _ (.call (Nat.zero_le _))
  | outside =>
    refine .ite (.map _ ((wt_one le_rfl).mono ?_)) (.pure _)
    exact le_add_left (Nat.le_mul_of_pos_right s (by unfold most upTo; omega))
  | aside =>
    refine .ite (Wt.then (n := s) (m := 0) (wt_one le_rfl) (fun _ => .map _ (.call le_rfl)) ?_) (.pure _)
    exact le_add_left (Nat.le_mul_of_pos_right s (by unfold most upTo; omega))
  | go x e =>
    refine Wt.then (n := a) (m := a + s * most text) (.call le_rfl) (fun b => ?_) (by omega)
    rcases b with _ | b
    · exact .map _ (.call (Nat.le_add_right ..))
    · dsimp only
      split_ifs with h
      exacts [.pure _, wt_moves _ _ _ _ (by omega)]
end MoulinUnaided.Whole.Pairwise.OnHosts
