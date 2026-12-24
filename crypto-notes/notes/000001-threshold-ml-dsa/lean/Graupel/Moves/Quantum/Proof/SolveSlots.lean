import Adaptive.Tables.Proof.Tie
import Graupel.Moves.Proof.NumCapsules
import Graupel.Moves.Quantum.Proof.SolvePlayers
import Quantum.Puncture.Proof.Lift
/-! # Across resharing with calls in superposition: the counts of the programs for slots -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Solve
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided costs_call costs_map costs_add costs_le costs_ite costs_elim costs_each costs_via costs_serve)
open Graupel.Adaptive.After (rate)
open Adaptive.Tables (Box)
open Adaptive.Tables.Box (queried solver)
open Graupel.Reshare.Moves.Capsules (Open opens leaves_store leaves_stores leaves_supply leaves_both)
open Quantum (plain_map plain_served)

/-! ## The reduction of the box -/
section
variable {K G α : Type} {RG : G → Type} {M : Box K}
/-- A call of an oracle weighs c, and the opening of a capsule o. -/
def levy (c o : ℕ) : M.Call G → ℕ | .hash .. | .other _ => c | .open .. => o | _ => 0
/-- The program makes at most one call, of an oracle. -/
abbrev Once (p : Prog (M.Call G) (Box.Call.Reply M RG) α) : Prop := Law.Plain (queried fun _ => true) p 1
theorem costs_plain {c o : ℕ} {p : Prog (M.Call G) (Box.Call.Reply M RG) α} (h : Once p) : Whole.Costs (levy c o) p c := by
  rcases p with _ | _ | ⟨x, k⟩
  · trivial
  · exact h.elim
  · refine ⟨by cases x <;> first | rfl | exact absurd h.1 nofun, fun r => ?_⟩
    have := h.2.2 r
    cases e : k r <;> rw [e] at this
    exacts [trivial, this.elim, absurd this.2.1 (by simp)]
variable [Nonempty K] (A : M.Player RG α) (e : M.E)
theorem solver_meets {c q d h} (hA : A.Meets c (Law.Plain (queried fun _ => true) · 1) q d h) :
    (solver A e).Meets (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · 1) q d 0 := by
  refine ⟨hA.1, fun i z _ => ?_⟩
  dsimp only; split_ifs
  any_goals trivial
  exact Quantum.Puncture.caps_watch _ _ _ _ (hA.2 _) (fun f s u =>
    plain_served (Adaptive.Tables.host_pointwise _ _ _ fun y _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) u s) _
theorem solver_asks {c o N} {mark} (m : ∀ y, (mark y).toNat ≤ sided (Sum.elim (fun _ => c) fun _ => o) c y)
    (h : ∀ i, Whole.Costs (levy c o) (A.tree i).skel N) : Proof.Solver.Asks (solver A e) mark N := fun i z _ => by
  dsimp only; split_ifs
  any_goals trivial
  refine Quantum.Puncture.calls_watch _ _ _ _ _ _ (Law.calls_map.2 ((costs_serve (fun x s => ?_) (h _) _).calls m))
  cases x <;> simp only [Box.host]
  case hash => split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  case «open» => refine costs_elim (costs_map ?_) fun _ => trivial; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  case other => exact costs_map (costs_call _ le_rfl)
  all_goals trivial
end

/-! ## The stores on the box -/
variable {E : Evaluator} {L : Line} {kem : Kem} {α β γ : Type} {σ : Seeded kem} {n : L.Place → ℕ} (pub : (box L σ n).Public) (back : Bool)
  (F : Prims E L kem.CT) {c o : ℕ}
theorem once_map (f : α → β) {p : Boxed σ n α} (h : Once p) : Once (f <$> p) := (plain_map f).2 h
theorem once_elim {x : Option β} {p : Boxed σ n α} {f : β → Boxed σ n α} (h : Once p) (h' : ∀ y, Once (f y)) : Once (x.elim p f) := by
  cases x; exacts [h, h' _]
theorem once_ite {b : Prop} [Decidable b] {p p' : Boxed σ n α} (h : Once p) (h' : Once p') : Once (if b then p else p') := by
  split_ifs <;> assumption
theorem once_spot (z) : Once (spot (σ := σ) (n := n) z) := ⟨rfl, one_pos, fun _ => trivial⟩
theorem once_hash (p x) : Once (hash (σ := σ) (n := n) p x) := ⟨rfl, one_pos, fun _ => trivial⟩
theorem once_plain (t k x) : Once (plain pub t k x) := once_elim (once_hash ..) fun _ => once_spot _
theorem once_pub (t k x) : Once ((shelled pub t).pub k x) := by
  cases x <;> first | exact once_plain .. | exact once_spot _
theorem once_tabled (v : Vault L kem) (h k x) : Once ((tabled (spot (σ := σ) (n := n))).secret v h k x) := by
  have base (c : L.Place) (x : PrfInput) : Once ((fun
      | .pad i j k x => Wide.part k <$> spot (.pad c ((k, x), i, j)) | .gate i j d l => spot (.gate ((i, j), d, l))
      | .coins i s u x => spot (.coins ⟨c, i, s, u, x⟩) : (x : PrfInput) → Boxed σ n x.Ans) x) := by
    cases x; exacts [once_map _ (once_spot _), once_spot _, once_spot _]
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact once_spot _ | exact once_ite (base ..) (once_spot _) | exact once_ite (once_spot _) (once_spot _)
theorem once_secret (t v h k x) : Once ((shelled pub t).secret v h k x) := by
  refine once_ite ?_ (once_pub pub t k x)
  cases x <;> first | exact once_elim (once_tabled ..) fun _ => trivial | exact once_tabled ..
theorem once_peek (t) (v : Vault L kem) (k x) : Once (v.peek (shelled pub t) k x) := once_elim (once_pub ..) fun _ => once_secret ..
theorem once_supply (t s ek u k x) (v : Vault L kem) : Once (supply (shelled pub t) s ek (.prf u k x) v) := by
  simp only [supply, Vault.read]; split
  exacts [once_ite (once_map _ (once_secret ..)) (once_map _ (once_map _ (once_peek ..))), once_map _ (once_map _ (once_peek ..))]
theorem once_named (t e p x) : Once (named pub back t e p x) :=
  once_ite (once_map _ (once_spot _)) (once_map _ (once_hash ..))
/-- A read weighs c, and one under the secret of a capsule that came weighs o more. -/
def charge (c o : ℕ) : Need L kem.CT → ℕ | .prf (.got _) .. => o + c | .prf .. => c | _ => 0
theorem costs_needs (s ek x y) : Whole.Costs (levy c o) (needs pub back s ek x y) (charge c o x) ∧
    Leaves (fun r => r.2.1.v.ring = y.1.v.ring ∧ r.2.1.v.start = y.1.v.start) (needs pub back s ek x y) := by
  obtain ⟨t, last⟩ := y
  have named' (e p x) : Leaves (fun r => r.2.v.ring = t.v.ring ∧ r.2.v.start = t.v.start) (named pub back t e p x) := by
    unfold named; split_ifs <;> exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  rcases x with ⟨u, k, x⟩ | _ | _
  · have rest : Whole.Costs (levy c o) (supply (shelled pub t) s ek (.prf u k x) t.v) (charge (L := L) c o (.prf u k x)) :=
      (costs_plain (once_supply ..)).mono (by cases u <;> simp [charge])
    cases u <;> cases x <;> try exact ⟨costs_map rest, leaves_bind (leaves_supply ..) fun _ => id⟩
    · simp only [needs]; split
      exacts [⟨costs_map (costs_plain (once_named ..)), leaves_bind (named' ..) fun _ => id⟩,
        ⟨costs_map (costs_plain (once_plain ..)), leaves_map _ fun _ => ⟨rfl, rfl⟩⟩]
    · refine ⟨costs_add (costs_call _ le_rfl) ?_, leaves_bind (leaves_true _) ?_⟩ <;> rintro (_ | _)
      exacts [costs_map (costs_plain (once_named ..)), costs_map (costs_plain (once_plain ..)),
        fun _ => leaves_bind (named' ..) fun _ => id, fun _ => leaves_map _ fun _ => ⟨rfl, rfl⟩]
  · simp only [needs]; split_ifs <;> exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩
theorem costs_senders (s : Seat L) : ∀ (l : List (Slot L n × Seat L × PrfIn kem.CT)) (u : Slot L n → Option Key), Whole.Costs (levy c o)
    (l.foldlM (fun (u : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then (fun (k : Key) => update u y.1 (some k)) <$>
      call (Box.Call.sender y.1) else pure u) u : Boxed σ n _) 0
  | [], _ => trivial
  | y :: l, u => by
    rw [List.foldlM_cons]
    exact costs_add (n := 0) (m := 0) (costs_ite (fun _ => costs_map (costs_call _ le_rfl)) trivial) (costs_senders s l)
/-- What a call costs, if the reads of a machine's call x cost k. -/
theorem costs_shells {w : Hatch L kem → ℕ} (t : Shell kem n) (look : ∀ z, c ≤ w (.inr z)) (ask : ∀ k x, c ≤ w (.inl (.ask k x)))
    (key : ∀ s ek x, Whole.Costs (charge c o) (store F s.2 x (t.v.ring s)) (w (.inl (.key s ek x)))) (x) :
    Whole.Costs (levy c o) (shells pub back F x t) (w x) := by
  rcases x with (⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _) | z
  · exact costs_map (costs_serve (fun x y => (costs_needs pub back s ek x y).1) (key s ek x) _)
  · exact costs_map (costs_map ((costs_plain (once_peek ..)).mono (ask ..)))
  · exact costs_le (costs_call (n := 0) _ le_rfl) (fun _ => costs_add (m := 0) (costs_senders s _ _) fun _ => trivial) (Nat.zero_le _)
  exacts [trivial, trivial, costs_map ((costs_plain (once_peek ..)).mono (look z))]
theorem opens_store (i : Party) (x : KeyCall L kem.CT) (g : Ring kem) : Whole.Costs (charge 0 1) (store F i x g) (opens 1 g x) := by
  rcases x with _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> simp only [store, opens]
  case link => cases g.sent r k; exacts [trivial, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩]
  case keep =>
    exact costs_add (n := 128 * 0) (m := 0) (costs_each fun _ => costs_ite (fun _ => trivial) (costs_call _ le_rfl))
      fun _ => costs_map (costs_call _ le_rfl)
  case send => split_ifs <;> exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  case draw => split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem open_after {v v' : Vault L kem} {s ek x g T} (h : Open v T) (a : Capsules.Waits (v.ring s) g x) (b : v'.ring = v.ring)
    (c : v'.start = v.start) : ∃ T', Open (v.after v' s g x) T' ∧ #T' + Capsules.price 1 v (.key s ek x) ≤ #T + (Door.key s ek x).sends.toNat := by
  have e := Capsules.after_ring v v' s g x
  have all (T') (mine : ∀ r k, (g.sent r k).isSome → (s, r, k) ∈ T') (rest : ∀ z ∈ T, z.1 ≠ s → z ∈ T') : Open (v.after v' s g x) T' := by
    refine ⟨fun d r k u => ?_, fun d r k => by rw [e.2, c, h.2]⟩
    rw [e.1, b] at u
    by_cases o : d = s
    · subst o; rw [update_self] at u; exact mine r k u
    · rw [update_of_ne o] at u; exact rest _ (h.1 d r k u) o
  rcases x with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _
  case send =>
    refine ⟨insert (s, r, k) T, all _ (fun r' k' u => (a r' k' u).elim ?_ fun u => mem_insert_of_mem (h.1 _ _ _ u.1))
      fun _ u _ => mem_insert_of_mem u, card_insert_le ..⟩
    rintro ⟨_, _, _, _, ⟨⟩⟩; exact mem_insert_self ..
  case link =>
    refine ⟨T.erase (s, r, k), all _ (fun r' k' u => (a r' k' u).elim nofun fun u => mem_erase.2 ⟨?_, h.1 _ _ _ u.1⟩)
      fun z u o => mem_erase.2 ⟨fun c => o (c ▸ rfl), u⟩, ?_⟩
    · rintro ⟨⟩; exact u.2 _ _ _ rfl
    · simp only [Capsules.price, opens]
      cases o : (v.ring s).sent r k
      exacts [card_erase_le, (card_erase_add_one (h.1 s r k (o ▸ rfl))).le]
  all_goals exact ⟨T, all _ (fun r k u => (a r k u).elim nofun fun u => h.1 _ _ _ u.1) fun _ u _ => u, le_rfl⟩
/-- The capsules that wait to be opened. -/
theorem leaves_shells (x : Hatch L kem) (t : Shell kem n) (T) (h : Open t.v T) : Leaves (fun y => ∃ T', Open y.2.v T' ∧
    #T' + x.elim (Capsules.price 1 t.v) (fun _ => 0) ≤ #T + (onBelow Door.sends x).toNat) (shells pub back F x t) := by
  rcases x with (⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _) | z
  · exact leaves_bind (leaves_both (I := fun y : Shell kem n × PrfIn kem.CT => y.1.v.ring = t.v.ring ∧ y.1.v.start = t.v.start)
      (fun x y i => i.1 ▸ i.2 ▸ (costs_needs (c := 0) (o := 0) pub back s ek x y).2) (leaves_store F ..) _ ⟨rfl, rfl⟩)
      fun y ⟨a, b, c⟩ => open_after h a b c
  · exact leaves_bind (leaves_stores F _ _ T h) fun _ => id
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_stores F _ _ T h) fun _ => id
  · exact leaves_bind (leaves_stores F _ _ T h) fun _ => id
  · exact leaves_bind (leaves_stores F _ _ T h) fun _ => id
  · exact leaves_map _ fun _ => ⟨T, h, le_rfl⟩

attribute [local irreducible] Leaves in
theorem unsent : Leaves (fun k => ∀ s r j, (k.2 s).sent r j = none) (rings L kem) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ _ _ _ => rfl

theorem costs_widen {p : Boxed σ n α} {k : ℕ} (h : Whole.Costs (levy c o) p k) : Whole.Costs (levy c o) (p.via (widen σ n)) k :=
  costs_via (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) h
theorem once_widen {p : Boxed σ n α} (h : Once p) : Once (p.via (widen σ n)) := by
  rcases p with _ | _ | ⟨x, k⟩
  · trivial
  · exact h.elim
  · have : ∀ r, Law.Plain (queried fun _ => true) ((k r).via (widen σ n)) 0 := fun r => by
      have := h.2.2 r
      cases e : k r <;> rw [e] at this
      exacts [trivial, this.elim, absurd this.2.1 (by simp)]
    cases x <;> first | exact ⟨rfl, one_pos, this⟩ | exact absurd h.1 nofun

/-! ## The player -/
variable {S : Source} (B : QuantumAdversary F S) {q d h M : ℕ}
section
variable (P : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) β)
  (emb : (z : P.Z) → Wider σ n (P.V z)) (fin : β → Shell kem n → γ)
/-- The answers that the layer P gets from the box. -/
def low : (y : Hatch L kem ⊕ P.Z) → Shell kem n → Wider σ n (Two Hatch.Reply P.V y × Shell kem n)
  | .inl x, t => (shells pub back F x t).via (widen σ n) | .inr z, t => (·, t) <$> emb z
attribute [local irreducible] rings shells
theorem player_tree : (player σ n back F S P emb fin B).tree pub = Quantum.after (closed (rings L kem) >>= fun k =>
      (P.first pub.1).serve (low pub back F P emb) ⟨.first pub.1 k.2, [], fun _ => none, []⟩) fun y =>
    (B.tree y.1.1).serve (Law.nest P.host (low pub back F P emb))
      (fun a s => (fun r => fin r.1 r.2) <$> (P.last a s.1).serve (low pub back F P emb) s.2) (y.1.2, y.2) := rfl
/-- The classical steps of the player are those of P on the adversary's classical steps. -/
theorem player_skel : ((player σ n back F S P emb fin B).tree pub).skel = closed (rings L kem) >>= fun k => (fun r => fin r.1 r.2) <$>
    (P.first pub.1 >>= fun y => (B.tree y.1).skel.serve P.host y.2 >>= fun r => P.last r.1 r.2).serve
      (low pub back F P emb) ⟨.first pub.1 k.2, [], fun _ => none, []⟩ := by
  refine (congrArg _ (player_tree ..)).trans ((Quantum.skel_after ..).trans ?_)
  simp only [serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left]
  exact (Prog.bind_assoc ..).trans (congrArg _ (funext fun k => congrArg _ (funext fun y => Quantum.skel_served ..)))
variable {P emb} (once : ∀ z, Once (emb z))
include once
omit pub in
theorem player_meets (pr : P.Profile (isOracle F) Sum.isRight (max · 1)) (caps : B.Caps (isOracle F) 1 q d h) :
    (player σ n back F S P emb fin B).Meets (fun _ => false) (Law.Plain (queried fun _ => true) · 1) q d 0 := by
  refine ⟨caps.1, fun pub => ?_⟩
  rw [player_tree]
  refine Quantum.caps_after_none fun y => Quantum.caps_serve _ (caps.2 _) (fun f s u => plain_served (k := 1 * 1)
    (Law.Pointwise.nest (o' := Sum.elim Sum.isRight fun _ => true) (fun x s hx => ?_) ?_) u s) _
  · obtain ⟨f, e, w⟩ := pr x s hx
    exact ⟨f, Pass.weigh_plain (w 1), e⟩
  · rintro ((_ | z) | z) t hx <;> try cases hx
    exacts [⟨_, once_widen (once_peek pub t t.v z.1 z.2), by rw [low, shells, Common.via_map]⟩, ⟨_, once z, rfl⟩]
theorem player_calls {u Inv φ a b K} (f : Funded P u (sided (Sum.elim (dues E 2 fun _ => 3 * 2) fun _ => 1) 1) Inv φ a b)
    (c : ∀ i, Whole.Costs u (B.tree i).skel K) : Whole.Costs (levy 1 1) ((player σ n back F S P emb fin B).tree pub).skel (a + (b + K)) := by
  rw [player_skel]
  refine costs_le (costs_via (w := fun _ => 0) (fun e => e.elim) (costs_none _))
    (fun k => costs_map (costs_serve ?_ (costs_open (A := fun i => (B.tree i).skel) f c _) _)) (zero_add _).le
  rintro (x | z) t
  · exact costs_widen (costs_shells pub back F t (fun _ => le_rfl) (fun _ _ => one_le_two)
      (fun s ek x => (costs_store F _ x _).weaken (by rintro (⟨_ | _ | _ | _ | _, _⟩ | _ | _) <;> simp [charge, Need.toll]) le_rfl) x)
  · exact costs_map (costs_plain (once z))
theorem player_opens {u Inv φ a b K} (f : Funded P u (sided (Sum.elim (dues E 0 fun _ => 1) fun _ => 0) 0) Inv φ a b)
    (c : ∀ i, Whole.Costs u (B.tree i).skel K) : Whole.Costs (levy 0 1) ((player σ n back F S P emb fin B).tree pub).skel (a + (b + K)) := by
  rw [player_skel]
  refine Spent.costs (P := fun _ _ => True) ((Capsules.spent_closed unsent _).bind
    fun k _ ⟨e, z⟩ => Spent.map ((spent_serve (b := 0) (fun k (t : Shell kem n) j => ∃ T, Open t.v T ∧ #T + k ≤ j)
      (fun _ _ _ _ l ⟨T, a, b⟩ => ⟨T, a, by omega⟩) ?_ _ _ _ _ (costs_open (A := fun i => (B.tree i).skel) f c _)
      ⟨∅, ⟨fun s r j u => by simp [Vault.first, z] at u, z⟩, by simp [e]⟩).mono fun _ _ _ => trivial))
  rintro (x | y) k t j ⟨T, a, b⟩
  swap; · exact Spent.map (spent_of (costs_plain (once y)) (leaves_true _) (Nat.zero_le _) fun _ _ _ l => ⟨T, a, le_trans b l⟩)
  have mark : (onBelow Door.sends x).toNat ≤ Sum.elim (dues E 0 fun _ => 1) (fun _ => 0) x := by
    rcases x with (⟨_, _, x⟩ | _ | _ | _ | _) | _
    case inl.key => cases x <;> exact Nat.le_refl _
    all_goals exact Nat.le_refl _
  refine spent_of (costs_widen (costs_shells (w := fun x => x.elim (Capsules.price 1 t.v) fun _ => 0) pub back F t (fun _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ _ => opens_store F ..) x)) (Adaptive.After.leaves_via' _ (leaves_shells pub back F x t T a)) ?_ fun r _ ⟨T', a', b'⟩ l => ⟨T', a', ?_⟩
  · rcases x with x | _
    exacts [(Capsules.price_le x a).trans ((Nat.le_add_right ..).trans b), Nat.zero_le _]
  · simp only [Sum.elim_inl] at b; omega
end
variable (test pass) (lost : β)
theorem funded_calls : ∃ Inv φ, Funded (players F S test pass (fun _ _ => pure lost) lost)
    (rate (price F 1 1 2 fun _ => 27000 * 2) 0) (sided (Sum.elim (dues E 2 fun _ => 3 * 2) fun _ => 1) 1) Inv φ (3 * 1) 0 :=
  funded_players F S _ _ (fun _ _ => pure lost) _ one_le_two (fun _ _ _ _ => (tolled_all ..).mono (by norm_num)) (fun _ _ => trivial) 1
theorem funded_opens : ∃ Inv φ, Funded (players F S test pass (fun _ _ => pure lost) lost)
    (rate (price F 0 0 0 fun x => ∑ _r ∈ told x, 128 * 1) 0) (sided (Sum.elim (dues E 0 fun _ => 1) fun _ => 0) 0) Inv φ (3 * 0) 0 :=
  funded_players F S _ _ (fun _ _ => pure lost) _ le_rfl (fun c r x s => (tolled_step (n := ∑ _r ∈ told x, 128 * 1) c r x s fun q me e ok => by
    rw [told_start e, sum_pair ok.2.2.ne]; exact capped_all 1 q me ok).mono (by omega)) (fun _ _ => trivial) 0
theorem price_asked (x : Call F S) : rate (price F 0 0 0 fun x => ∑ _r ∈ told x, 128 * 1) 0 x ≤ ∑ r, 128 * 1 * (isRequest F r x).toNat := by
  rcases x with (((_ | _) | ⟨_, _, x⟩ | _ | _) | _) | _
  any_goals exact Nat.zero_le _
  exact (sum_le_sum (g := fun r => 128 * 1 * (decide (r ∈ told x)).toNat) fun r m => by simp [m]).trans (sum_le_sum_of_subset (subset_univ _))
attribute [local irreducible] player solver Law.Calls Whole.Costs Quantum.Attacker.Meets in
theorem slots (caps : B.Caps (isOracle F) 1 q d h) (moves : ∀ x, Law.Calls (!isOracle F ·) (B.tree x).skel M)
    (asked : ∀ x r, Law.Calls (isRequest F r) (B.tree x).skel (n r)) : Solver.Slots B q d h M n := fun σ back e => by
  have once (z : Oracles) : Once (call (Box.Call.other (Sum.inr z)) : Wider σ n _) := ⟨rfl, one_pos, fun _ => trivial⟩
  obtain ⟨_, _, f⟩ := funded_calls (S := S) F (fun _ _ _ _ _ => True) (fun _ => true) ()
  obtain ⟨_, _, g⟩ := funded_opens (S := S) F (fun _ _ _ _ _ => True) (fun _ => true) ()
  have skel (i) : Law.Calls (isOracle F) (B.tree i).skel h := by
    have : B.Meets (isOracle F) (Law.Plain (isOracle F) · 1) q d h := caps
    unfold Quantum.Attacker.Meets at this
    exact (this.2 i).skel
  intro P
  unfold P Solver.slot
  exact ⟨solver_meets (M := box L σ n) _ e (player_meets back F B _ once (profile_players F S _ _ _ _) caps),
    solver_asks (M := box L σ n) _ e (by rintro ((_ | _) | _) <;> rfl) fun i => (player_calls i back F B _ once f
      fun i => (costs_of_two (skel i) (moves i)).weaken (Solve.price_le F S) le_rfl).mono (by rw [max_self]; omega),
    solver_asks (M := box L σ n) _ e (by rintro ((_ | _) | _) <;> rfl) fun i => (player_opens i back F B _ once g
      fun i => (costs_of_many (fun _ => 128 * 1) (asked i)).weaken (price_asked F) le_rfl).mono (by rw [← mul_sum]; omega)⟩
end Graupel.Reshare.Moves.Steady.Solve
