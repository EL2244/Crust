import Graupel.Adaptive.Quantum.Proof.After.CountBase
import Graupel.Moves.Proof.CountFront
import Graupel.Moves.Quantum.Proof.UpperPlan
import Quantum.Proof.BaseLaw
/-! # Across resharing, with calls in superposition: the calls below the layer front -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Edge
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided byMark costs_call costs_map costs_add costs_le costs_ite costs_elim costs_via)
open Graupel.Falls (Spent Funded Owns spent_of owns_run)
open Graupel.Falls.Wide.Steady (weigh_elim weigh_ite)
open Graupel.Adaptive.After (rate)
open Graupel.Reshare.AfterKeygen (machines)
open Graupel.Adaptive.After.Steady.Count (funded_staged spent_wider weigh_widen)
open Graupel.Reshare.Moves.Wide (Both)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type}

theorem within_serve {w : Q → ℕ} {w' : Q' → ℕ} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {Φ : σ → ℕ}
    (h : ∀ x s, Count.Within w' (H x s) Φ (Φ s + w x)) {p : Prog Q R α} {n} (c : Whole.Costs w p n) (s) : Count.Within w' (p.serve H s) Φ (Φ s + n) := by
  induction p generalizing n s with
  | ret => exact fun k m u => show Φ s + k ≤ m by omega
  | draw q f ih => exact fun k m u b hb => ih b (c b hb) s k m u
  | ask x f ih =>
    exact fun k m u => (h x s (n - w x + k) m (by have := c.1; omega)).bind fun r j v => ih r.1 (c.2 r.1) r.2 k j (by omega)

/-! ## Values that wait to be kept -/
/-- The read of a pad or a gate value under a hidden key, whose value is not kept yet, and the number of such reads. -/
def waits (c : Cache) : Event L kem.CT → Bool | .used _ k (.base y) true => Spare y ∧ c k y = none | _ => false
def pending (c : Cache) (v : Vault L kem) : ℕ := v.log.countP (waits c)
theorem pending_note (c) (v : Vault L kem) (x) : pending c (v.note x) ≤ pending c v + 1 :=
  List.countP_cons.trans_le (by split_ifs; exacts [le_rfl, Nat.le_succ _])
theorem pending_keep {c : Cache} {v : Vault L kem} {h k y} (m : .used h k (.base y) true ∈ v.log) (u : Spare y ∧ c k y = none) (r) :
    pending (update c k (update (c k) y (some r))) v + 1 ≤ pending c v := by
  have less (l : List (Event L kem.CT)) : l.countP (waits (update c k (update (c k) y (some r)))) ≤ l.countP (waits c) :=
    List.countP_mono_left fun x _ => by
      unfold waits; split; swap; · exact id
      rename_i k' y' _
      simp only [decide_eq_true_eq]
      refine And.imp_right fun z => ?_
      by_cases a : k' = k
      · subst a; rw [update_self] at z
        by_cases b : y' = y
        · subst b; exact u.2
        · rwa [update_of_ne b] at z
      · rwa [update_of_ne a] at z
  obtain ⟨l, l', e⟩ := List.append_of_mem m
  have := less l; have := less l'
  simp only [pending, e, List.countP_append, List.countP_cons, waits, update_self, u, reduceCtorEq, and_false, and_self, decide_true,
    decide_false, Bool.false_eq_true, if_true, if_false] at *
  omega

/-! ## The stores and the chores -/
variable {w : Both E L → ℕ} {d g e : ℕ} (l : ∀ x, w x ≤ byMark Wide.Steady.looks d g x) (c : Cache)
/-- A look below weighs d, another request g, and a private call e. -/
abbrev Paying (w : Both E L → ℕ) (e : ℕ) (p : Lower E L kem α) (n : ℕ) : Prop := Whole.Costs (sided w e) p n
/-- The price n pays for the calls, and b for each value that waits. -/
abbrev Saved (w : Both E L → ℕ) (e b : ℕ) (c : Cache) (p : Lower E L kem (α × Vault L kem)) (v : Vault L kem) (n : ℕ) : Prop :=
  Count.Within (sided w e) p (b * pending c ·) (b * pending c v + n)
theorem saved {b n n' : ℕ} {p : Lower E L kem α} {β} {f : α → β × Vault L kem} {v} (h : Paying w e p n) (u : ∀ a, pending c (f a).2 ≤ pending c v)
    (le : n ≤ n') : Saved w e b c (f <$> p) v n' :=
  within_of (costs_map h) (leaves_map _ fun a => by have := Nat.mul_le_mul_left b (u a); omega) (by omega)
include l
theorem paying_below (x) : Paying (kem := kem) w e (below x) (d + g + e) :=
  costs_call _ ((l x).trans (by unfold byMark; split_ifs <;> omega))
theorem paying_secret (v : Vault L kem) (h k x) : Paying w e (relayed.secret v h k x) (d + g + e) := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact costs_call _ (Nat.le_add_left ..) | exact costs_ite (fun _ => paying_below l _) (costs_call _ (Nat.le_add_left ..))
theorem paying_peek (v : Vault L kem) (k x) : Paying w e (v.peek relayed k x) (d + g + e) :=
  costs_elim (costs_call _ (Nat.le_add_left ..)) fun _ => paying_secret l ..
theorem paying_spare (v : Vault L kem) (k) {y} (u : Spare y) : Paying w e (v.peek relayed k (.base y)) (g + e) := by
  refine costs_elim (costs_call _ (Nat.le_add_left ..)) fun h => ?_
  rcases y with _ | _ | _ <;> first | exact u.elim | rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _
  all_goals first
    | exact costs_call _ (Nat.le_add_left ..)
    | exact costs_ite (fun _ => costs_call _ ((l _).trans (Nat.le_add_right ..))) (costs_call _ (Nat.le_add_left ..))
theorem paying_relay (z : Oracles) : Paying (kem := kem) w e (relay z) (d + g + e) := by
  rcases z with z | z; exacts [paying_below l _, costs_call _ (Nat.le_add_left ..)]
variable {a b : ℕ} (ha : d + g + e + b ≤ a) (hb : g + e ≤ b)
include ha
theorem saved_querying (z) (v : Vault L kem) : Saved w e b c (querying z v) v a := by
  rcases z with z | z
  exacts [saved c (paying_relay l z) (fun _ => le_rfl) (by omega), saved c (paying_peek l ..) (fun _ => le_rfl) (by omega)]
theorem saved_read (v : Vault L kem) (s u k x) {f : Label L kem.CT → Lower E L kem α} (h : ∀ y, Paying w e (f y) (d + g + e)) (known) :
    Saved w e b c (v.read relayed s u k x f known) v a := by
  have ask (v' : Vault L kem) (u : pending c v' = pending c v) : Saved w e b c (Prod.map known id <$> v'.ask relayed k x) v a := by
    rw [Vault.ask, Text.map_twice]; exact saved c (paying_peek l ..) (fun _ => u.le) (by omega)
  unfold Vault.read; split
  · split_ifs
    · exact saved c (h _) (fun _ => le_rfl) (by omega)
    · exact within_of (costs_map (h _)) (leaves_map _ fun _ => by
        have := Nat.mul_le_mul_left b (pending_note c v (.used ‹_› k x true)); dsimp only; rw [Nat.mul_succ] at this; omega) (by omega)
    · exact ask _ (by cases x <;> rfl)
  · exact ask _ rfl
include hb
variable (F : Prims E L kem.CT)
theorem saved_doing (s ek holds x v) : Saved w e b c (doing F s ek holds x v) v (chore a b x) := by
  rcases x with (z | x | x) | x | ⟨j, x⟩ | _
  · exact saved c (paying_relay l z) (fun _ => le_rfl) (show _ ≤ a by omega)
  · exact within_of (c := 0) trivial (zero_add _).le (Nat.zero_le _)
  · have all (v' : Vault L kem) (u : pending c v' = pending c v) : Saved w e b c (stores F relayed (.key s ek x) v') v
        (chore a b (.own (.key x))) := fun k m le => Falls.Spent.map ((within_serve (w := Need.toll _) (fun
          | .prf .., _ => saved_read l c ha _ _ _ _ _ (fun _ => paying_secret l ..) _
          | .wrap .., _ | .unwrap _, _ => within_of (c := 0) trivial (show 0 + _ ≤ _ + 0 from (zero_add _).le) (Nat.zero_le _))
        (costs_store F _ x _) v' k m (u ▸ le)).mono fun y _ => by cases x <;> first | exact id | (simp only [Vault.after]; split <;> exact id))
    exact all _ (by split <;> rfl)
  · refine saved c (costs_call (n := wage a b x) _ ((l x).trans ?_)) (fun _ => le_rfl) le_rfl
    have : Wide.Steady.looks x → x.isOra := by unfold Wide.Steady.looks; split <;> first | exact id | nofun
    unfold byMark wage; split_ifs with u v <;> first | omega | exact absurd (this u) v
  · simp only [doing]; split
    · exact within_of (c := 0) trivial ((zero_add _).trans_le (Nat.mul_le_mul_left _ (pending_note ..))) (Nat.zero_le _)
    · exact within_of (c := 0) trivial ((zero_add _).trans_le (Nat.le_add_right ..)) (Nat.zero_le _)
    · exact within_of (c := b) (costs_le (costs_call (n := e) _ le_rfl) (fun _ => costs_map (costs_call (n := g) _ (l _))) (by omega))
        (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)
  · exact saved_read l c ha (v.join ..) _ _ _ _ (fun _ => costs_pure) _
omit F ha in
theorem spent_gather (v : Vault L kem) (k n) (u : b * pending c v + k ≤ n) :
    Spent (sided w e) (gather v c) n fun c m => b * pending c v + k ≤ m := by
  unfold gather
  suffices ∀ t : List (Event L kem.CT), t ⊆ v.log → ∀ c n, b * pending c v + k ≤ n →
    Spent (sided w e) (t.foldlM _ c) n fun c m => b * pending c v + k ≤ m from this _ (List.Subset.refl _) c n u
  intro t
  induction t with
  | nil => exact fun _ _ _ => id
  | cons x t ih =>
    intro s c n u
    refine Spent.bind (P := fun c m => b * pending c v + k ≤ m) ?_ (ih fun _ m => s (List.mem_cons_of_mem _ m))
    beta_reduce; split; swap; · exact u
    split_ifs with z; swap; · exact u
    have := fun r => (Nat.mul_succ ..).symm.trans_le (Nat.mul_le_mul_left b (pending_keep (s List.mem_cons_self) ⟨z.1, z.2.2⟩ r))
    exact Falls.Spent.map (spent_of (paying_spare l v _ z.1) (leaves_true _) (by have := this (PrfInput.dist _).support_nonempty.some; omega)
      fun r m _ _ => by have := this r; omega)

/-! ## The layer -/
omit l ha hb in
/-- What is set aside for corruptions and for the values that wait. -/
def reserve (a b : ℕ) (c : Cache) (h : Holding F) : ℕ := Count.aside F a b h + b * pending c h.vault
theorem within_fronting (f x h) : Count.Within (sided w e) (fronting F f x h) (reserve F a b c) (reserve F a b c h + price F a b x) := fun k m le => by
  have doing := saved_doing l c ha hb F
  have asks := saved_querying (kem := kem) l c ha
  simp only [reserve] at le ⊢
  have stay : Count.aside F a b h + b * pending c h.vault + k ≤ m := by omega
  rcases x with z | ⟨i, run, x⟩ | i | _
  · exact Falls.Spent.map ((asks z h.vault (Count.aside F a b h + k) m (by change _ + a + k ≤ m at le; omega)).mono fun _ _ u => by
      show Count.aside F a b h + _ + k ≤ _; dsimp only at u ⊢; omega)
  all_goals change _ + (54000 * a + 2 ^ 20 * b) + k ≤ m at le; simp only [fronting]
  · split_ifs; swap; · exact stay
    refine fun s _ => (Falls.Wide.spent_and (within_serve (doing _ _ _) (priced_slim ..) _ (Count.aside F a b h + 27000 * a + 924673 * b + k) m (by omega))
      (Key.leaves_served _ (grows_slim ..) _)).bind fun y n ⟨u, c, v⟩ => ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (due_grow (fun s => 27000 * a * (h.past s).length + b * ((h.past s).length + load h.notes s.1))
      (fun j => (27000 * a + b) * (if j = i then 1 else 0) + b * if j.1 = c then 7224 else 0) (corrupt_step ..) fun j => ?_) _) _) ?_
    · have := Nat.mul_le_mul_left b (v j.1)
      simp only [length_update, Nat.mul_add, Nat.add_mul] at this ⊢; omega
    · have e : ∑ j : Seat L, (if j.1 = c then 7224 else 0) = 924672 := by rw [Fintype.sum_prod_type, sum_comm]; simp
      simp only [Count.aside, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, e] at u ⊢; omega
  · by_cases u : h.log.Corrupt i
    · rw [if_neg (not_not.2 u)]; exact stay
    rw [if_pos u]
    have := due_fall (fun s => 27000 * a * (h.past s).length + b * ((h.past s).length + load h.notes s.1)) u
    let rest := Count.aside F a b { h with log := h.log.add (.corrupt i) }
    have last (y : RQ × Vault L kem) (n) (v : b * pending c y.2 + (27000 * a * (h.past i).length + rest + k) ≤ n) : Spent (sided w e) (do
        let ring ← stores F relayed (.fall i (if h.marks.holds i then y.1 else shareOf (h.core i))) y.2
        let z ← (history F (withShare (h.start i) y.1, ring.1) (h.past i)).serve querying ring.2
        pure (some (f z.1), { h with log := h.log.add (.corrupt i), vault := z.2 })) n
        fun (r : Move.Reply (S := scheme F) (.corrupt i) × Holding F) m => Count.aside F a b r.2 + b * pending c r.2.vault + k ≤ m := by
      refine (within_serve asks (costs_history F _ _) _ (rest + k) n (le_trans (le_of_eq ?_) v)).bind fun _ _ v => by
        show rest + _ + k ≤ _; dsimp only at v ⊢; omega
      cases y.2.origin i <;> simp only [Nat.add_assoc] <;> rfl
    replace : 27000 * a * (h.past i).length + b * ((h.past i).length + load h.notes i.1) + rest ≤ Count.aside F a b h := by
      simpa only [rest, Count.aside, corrupt_fall] using this
    by_cases few : #{j | h.log.Corrupt (i.1, j)} + 1 < L.t i.1
    · rw [if_pos few]; exact (within_serve (doing _ _ _) (priced_falling ..) _ _ m (by omega)).bind last
    · rw [if_neg few]; exact last (0, h.vault) m (by dsimp only; omega)
  · exact stay
variable {F} {S : Source}
attribute [local irreducible] rings
theorem funded_front {k : ℕ} (lk : k ≤ g) : Funded (Moves.front F S) (rate (price F a b) g) (sided (rate w k) e)
    (Sum.elim (fun _ => True) fun _ => True) (Sum.elim (reserve F a b c ·.2) (reserve F a b c ·.2)) (3 * d) 0 := by
  have ora (z) : Paying (kem := kem) w e (relay (.inl z)) d := costs_call _ (l _)
  unfold Moves.front
  refine funded_staged (Inv := fun _ => True) (fun _ j => spent_wider (within_of (c := 0 + (d + (d + (d + 0)))) ?_ ?_ (by omega) j _ le_rfl))
    (fun x s j n _ u => spent_wider ((within_fronting l c ha hb F _ x s j n (by omega)).mono fun _ _ v => ⟨trivial, v⟩)) ?_
    (fun _ t j n u => ⟨show k ≤ n by omega, fun _ => show reserve F a b c t + j ≤ n - k by omega⟩)
    (fun _ t j n u => ⟨show k ≤ n by omega, fun _ => ⟨trivial, show reserve F a b c t + j ≤ n - k by omega⟩⟩) fun _ _ _ => trivial
  · exact costs_add (costs_via (w := fun _ => 0) (fun e => e.elim) (costs_none _)) fun _ => costs_add (ora _) fun _ =>
      costs_add (ora _) fun _ => costs_add (ora _) fun _ => costs_pure
  · iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    show (_ : ℕ) ≤ _; simp [reserve, Count.aside, due, load, pending, Vault.first]; omega
  · rintro (z | _ | i | _) t j n u <;> refine spent_wider ?_
    case step => exact le_trans (Nat.le_add_right ..) u
    all_goals exact within_fronting l c ha hb F bare _ t j n ((Nat.add_right_comm ..).trans_le u)
omit ha hb in
/-- The weight of the layer's own calls. -/
theorem owns_front {k : ℕ} (lk : k ≤ g) {A : Adversary F S} {M : ℕ} (sends : Sends (isOracle F) A M) :
    Owns (front F S) (isOracle F) (sided (rate w k) e) A (3 * d + (54000 * d + 2 ^ 21 * g + 2 ^ 21 * e) * M) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 54000 * d + 2 ^ 21 * g + 2 ^ 21 * e := ⟨_, rfl⟩
  have paid (c) := funded_front (F := F) (S := S) (e := e) l c le_rfl le_rfl lk
  let φ (c : Cache) : (Moves.front F S).σ → ℕ :=
    Sum.elim (reserve F (d + g + e + (g + e)) (g + e) c ·.2) (reserve F (d + g + e + (g + e)) (g + e) c ·.2)
  rw [← hp]
  refine owns_run (fun m s n => φ s.2 s.1 + p * m ≤ n) (fun x m s n hx u => ?_) (fun y _ s _ _ => ?_) sends fun i => ?_
  · have step := ((paid s.2).host x s.1 (p * m) n (by cases s.1 <;> trivial) (le_trans (by
      have : rate (price F (d + g + e + (g + e)) (g + e)) g x ≤ p := by
        rcases x with (x | _) | _
        exacts [(if_neg hx).trans_le (by omega), show g ≤ _ by omega, show g ≤ _ by omega]
      show φ s.2 s.1 + _ + _ ≤ _; rw [Nat.mul_succ]; omega) u)).mono fun _ _ v => v.2
    rcases x with ((z | _ | i | _) | _) | _
    case inl.inl.oracle => exact (hx rfl).elim
    case inl.inl.corrupt =>
      refine step.bind fun r j v => Falls.Spent.map (spent_wider ?_)
      rcases r with ⟨_, r | r⟩ <;> exact (spent_gather l s.2 le_rfl r.2.vault _ j
        ((Nat.add_left_comm ..).trans_le ((Nat.add_assoc ..).symm.trans_le v))).mono fun _ _ v =>
        (Nat.add_assoc ..).trans_le ((Nat.add_left_comm ..).trans_le v)
    all_goals exact Falls.Spent.map step
  · exact ((paid s.2).last y s.1 (by cases s.1 <;> trivial)).mono (Nat.zero_le _)
  · exact Falls.Spent.map (((paid _).first i _).mono fun _ _ u => u.2)
omit l ha hb
variable (F S)
theorem profile_front : (front F S).Profile (isOracle F) (onBelow (onBelow Wide.Steady.looks)) (max · 1) := by
  have below {k} (x : Both E L) (h : Wide.Steady.looks x) : Weigh Wide.Steady.looks k (below (kem := kem) x) (max k 1) := weigh_below h (le_max_left ..)
  rintro (((z | _ | _ | _) | _) | _) ⟨s, c⟩ hx <;> try cases hx
  rcases z with z | ⟨κ, x⟩
  · refine ⟨(relay z).via Adaptive.After.widen, by rcases s with s | s <;> rcases z with z | z <;> rfl, fun k => weigh_widen ?_⟩
    rcases z with z | z; exacts [below _ rfl, weigh_side _ (le_max_right ..)]
  refine ⟨_, rfl, fun k => weigh_widen (weigh_elim (weigh_side _ (le_max_right ..)) fun h => ?_)⟩
  rcases x with ⟨_ | _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _
  case base.pad | base.gate => dsimp only [cached]; erw [if_pos trivial]; trivial
  case' base.coins => dsimp only [cached]; erw [if_neg id]
  all_goals rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> first
    | exact weigh_side _ (le_max_right ..) | exact weigh_ite (below _ rfl) (weigh_side _ (le_max_right ..))
theorem fronted : Fronted := fun S E L kem F => by
  refine ⟨profile_front F S, ?_, fun A M _ sends => ⟨?_, (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_front F S)).2.1 A _ ?_, fun i => ?_⟩⟩
  · obtain ⟨k⟩ := Quantum.nonempty_of_host (fun e (_ : Unit) => e.elim) (rings L kem) ()
    obtain ⟨y⟩ := Quantum.nonempty_of_host (fun z (_ : Unit) => (Oracle.dist z).map (·, ())) (dealt L) ()
    let c := machines F k.1 y.1 0 0
    exact ⟨.inl (false, ⟨⟨(y.1, k.1), []⟩, (k.1, ∅), c, c, fun _ => [], .start, ⟨fun _ _ => none, [], []⟩, .first k.1 k.2⟩), fun _ _ => none⟩
  · exact (owns_front (d := 1) (g := 0) (e := 0) (fun _ => le_rfl) le_rfl sends).own
      (by rintro (((x | _) | _) | _); exacts [by unfold byMark; cases h : Wide.Steady.looks x <;> simp [sided, rate, h], le_rfl, le_rfl, le_rfl]) (by omega)
  · exact (owns_front (d := 0) (g := 1) (e := 0) (fun _ => le_rfl) le_rfl sends).own
      (by rintro (((x | _) | _) | _); exacts [by unfold byMark; cases h : Wide.Steady.looks x <;> simp [sided, rate, h], le_rfl, le_rfl, le_rfl]) (by omega)
  · refine Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) ?_ i
    have few (f : Bytes × Sig) (g : Holding F) : Key.Hinted (if weight f.2.h ≤ 55 ∧ Fit g.log then some f else none) := by
      intro x hx; split_ifs at hx with h <;> cases hx; exact h.1
    rintro f ⟨_ | ⟨_ | _, g⟩, _⟩ -; exacts [nofun, nofun, few f g]
end Graupel.Reshare.Moves.Steady.Edge
