import MoulinTables.Proof.Two.Engine.Digest.Book
import MoulinTables.Proof.Two.Engine.Digest.Scheme

/-! # The program makes no stray call and keeps to the weights -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_ite)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type} {K : ℕ}

section General
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type}
theorem spent_bind {w : Q → ℕ} {J : α → Prop} {x : Prog Q R α} {f : α → Prog Q R β} {a b m : ℕ} (hx : x.Spent w a) (l : Leaves J x)
    (hf : ∀ r, J r → (f r).Spent w b) (le : a + b ≤ m) : (x >>= f).Spent w m := by
  induction x generalizing a m with
  | ret y => exact Spend.mono (hf y l) (by omega)
  | draw q k ih => exact fun y => ih y (hx y) (l y) le
  | ask z k ih => exact ⟨hx.1.trans (by omega), fun r => ih r (hx.2 r) (l r) (by have := hx.1; omega)⟩
theorem spent_apart {w w' : Q → ℕ} {o : Q → Bool} {x : Prog Q R α} {m : ℕ} (h : x.Calls o 0) (h' : x.Spent w' m) (e : ∀ c, o c = false → w c = w' c) :
    x.Spent w m := by
  induction x generalizing m with
  | ret y => trivial
  | draw q k ih => exact fun y => ih y (h y) (h' y)
  | ask z k ih =>
    have a : o z = false := by simpa using h.1
    exact ⟨(e z a).trans_le h'.1, fun r => e z a ▸ ih r (by simpa using h.2 r) (h'.2 r)⟩
theorem calls_of_via {o : Q → Bool} {o' : Q' → Bool} {g : (c : Q) → Prog Q' R' (R c)}
    (hg : ∀ c (k : R c → Prog Q' R' α) n, (g c >>= k).Calls o' n → (o c).toNat ≤ n ∧ ∀ r, (k r).Calls o' (n - (o c).toNat))
    {x : Prog Q R α} {n : ℕ} (h : (x.via g).Calls o' n) : x.Calls o n := by
  induction x generalizing n with
  | ret y => trivial
  | draw q k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨(hg z _ n h).1, fun r => ih r ((hg z _ n h).2 r)⟩
end General

/-- The weights, where a stray call costs `K`. -/
def cost' (K : ℕ) : V.Call ⊕ (scheme G).Call → ℕ := Sum.elim (fun _ => 0) fun c => if (scheme G).stray c then K else (scheme G).weight c
/-- The same on the calls of the game on keys. -/
def bigCost (K : ℕ) : Big L → ℕ
  | .inr (.hash (.body v _ _ k)) => if Small v ∧ k.2.length ≤ 16 then 83 else K
  | .inr (.hash (.lock v ..)) => if Small v then 34 else K
  | .inl (.inl (.inr (.pad _ (.list l) _))) => if Paired l then 17 else K
  | .inl (.inl (.inr (.pad _ (.step v) _))) => if Small v then 33 else K
  | _ => 0
theorem spent_own (u : Use L) (z : Z u) {P : Prop} [Decidable P] {b : ℕ} (e : Good u z ↔ P) (h : P → (wood u z).trees.length ≤ b) :
    (own G u z).Spent (cost' G K) (if P then b else K) := by
  refine Spend.call ?_
  by_cases g : P
  · exact (if_neg (by simpa [Digest.Scheme.stray] using e.2 g)).trans_le ((h g).trans_eq (if_pos g).symm)
  · exact (if_pos (by simpa [Digest.Scheme.stray] using mt e.1 g)).trans_le (if_neg g).ge
theorem spent_other {a : Keying.A L} (h : ∀ u z, Sum.inl a ≠ place u z) : (other G a).Spent (cost' G K) 0 :=
  Spend.call (if_neg (by simpa [Digest.Scheme.stray] using h)).le
theorem spent_route (c : Big L) : (routeD G c).Spent (cost' G K) (bigCost K c) := by
  rcases c with ((c | z) | z) | z
  · exact Spend.call le_rfl
  · rcases z with ⟨k, a | l | v, b⟩ | _ | _ | _
    case pad.list => exact Spend.map (spent_own G (.pad k false b) l Iff.rfl size_list)
    case pad.step => exact Spend.map (spent_own G (.pad k true b) v Iff.rfl size_view)
    all_goals exact spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)
  · exact spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)
  · rcases z with z | _ | _ | _ | _ | _ | _
    · cases z
      case body v i j k =>
        exact spent_own G (.body i) (v, j, k) Iff.rfl fun h => (trees_both ..).trans_le (Nat.add_le_add (size_view h.1) (size_chain h.1 j h.2))
      case lock v i j k => exact spent_own G (.lock i j) (v, k) Iff.rfl fun h => (trees_both ..).trans_le (Nat.add_le_add (size_view h) le_rfl)
      all_goals exact spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)
    all_goals exact spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)
theorem spent_shifted {x : Two.Code p α} {m : ℕ} (h : x.Spent (shiftCost K) m) : (shiftedD G x).Spent (cost' G K) m := by
  refine Spend.via ?_ h
  rintro (z | z)
  · exact spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)
  · cases z
    case plus κ l i => exact spent_own G (.shift κ i) l Iff.rfl size_list
    all_goals trivial

/-! ## The code on keys -/
theorem spent_ask (z : L.Ask) {m : ℕ} (h : bigCost K (.inl (.inl (.inr z)) : Big L) ≤ m) : (L.ask z).Spent (bigCost K) m := by
  rw [Layers.ask, port, via_call]; exact Spend.call h
theorem spent_port (x : V.Game α) : (port (L.lift x) : F.Code L.Call L.Ans α).Spent (bigCost K) 0 := by
  rw [port, Layers.lift, via_via]
  exact Spend.via (w := fun _ => 0) (fun _ => by rw [via_call]; exact Spend.call le_rfl) (Spend.none _ (fun _ => rfl) 0)
theorem spent_all {ι β : Type} [Fintype ι] {f : ι → F.Code L.Call L.Ans β} (h : ∀ i, (f i).Spent (bigCost K) 0) : (Wire.all f).Spent (bigCost K) 0 :=
  Spend.map (Spend.each (a := 0) fun _ => h _)
/-- The weight of a message. -/
def heavy (p : Profile) : Label p → ℕ | .commit _ => 0 | _ => p.N * 33 + 16 * 34 + 16 * 83
theorem spent_send (m : Mine F.R) (k j chals t A y) {l : Label p} (h : Light l) : (L.send m k j chals t A y l).Spent (bigCost K) (heavy p l) := by
  have pads {a : ℕ} (e : ∀ κ i, bigCost K (.inl (.inl (.inr (.pad κ l i))) : Big L) ≤ a) : (L.pads L.ask k j l).Spent (bigCost K) (p.N * a) :=
    Spend.each fun i => by cases k i; exacts [trivial, Spend.map (spent_ask _ (e ..))]
  cases l with
  | commit a =>
    refine Spend.zero (pads (a := 0) fun _ _ => le_rfl) fun _ => Spend.zero (Spend.ite (Spend.map ?_) trivial) fun _ =>
      Spend.zero (Spend.ite (Spend.map (spent_all fun _ => Spend.call le_rfl)) trivial) fun _ => trivial
    exact Spend.zero (spent_all fun _ => Spend.map (Spend.call le_rfl)) fun _ => Spend.zero (spent_all fun _ => Spend.map (Spend.call le_rfl)) fun _ =>
      Spend.zero (spent_all fun _ => Spend.map (Spend.call le_rfl)) fun _ => trivial
  | list l => exact Spend.bind (b := 0) (pads (a := 33) fun _ _ => (if_pos h).trans_le (by norm_num)) (fun _ => trivial) (by simp only [heavy]; omega)
  | step v =>
    refine Spend.bind (b := 16 * 34 + 16 * 83) (pads (a := 33) fun _ _ => (if_pos h.1).le) (fun _ => Spend.bind (b := 16 * 83)
      (Spend.map (Spend.each (a := 34) fun i => Spend.ite (Spend.map (Spend.call (if_pos h.1).le)) trivial)) (fun _ => Spend.last
      (Spend.map (Spend.each (a := 83) fun i => Spend.ite (Spend.call (if_pos ⟨h.1, ?_⟩).le) trivial)) fun _ => trivial) le_rfl) (by simp only [heavy]; omega)
    simp [Mine.chain]
abbrev TidyAt {β : Type} (r : β × F.Home) : Prop := Tidy r.2.desk.book
variable (N : ℕ) (key : Key)
theorem quiet_turn {x : F.Turn C C' L.Post} (hx : Digests.Allows L x) (no : ∀ y, x ≠ .late y) {s : St L} (h : Tidy s.1.desk.book) :
    (L.turn N key 0 x s).Spent (bigCost K) 0 ∧ Leaves (fun r => Tidy r.2.1.desk.book) (L.turn N key 0 x s) := by
  obtain ⟨s, k⟩ := s
  cases x with
  | late y => exact absurd rfl (no y)
  | fix | read => exact hx.1.elim
  | «show» => exact hx.2.elim
  | hash z =>
    refine ⟨Spend.map (Spend.map (Spend.call ?_)), leaves_map' (leaves_map _ fun _ => h) fun _ a => a⟩
    cases z <;> first | exact le_rfl | exact hx.2.elim
  | key named ring gram =>
    simp only [Layers.turn, Frame.turn]
    refine ⟨Spend.map (Spend.ite trivial (Spend.ite ?_ trivial)), leaves_map' (J := TidyAt) (leaves_ite h (leaves_ite ?_ h)) fun _ a => a⟩
    · exact Spend.zero (Spend.forM (fun _ => spent_port _) _) fun _ => Spend.zero (Spend.forM (fun _ => spent_port _) _) fun _ => trivial
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => h
  | draw j =>
    simp only [Layers.turn, Frame.turn]
    refine ⟨Spend.zero (Spend.ite trivial (Spend.map (spent_port _))) fun _ => Spend.ite (Spend.zero (Spend.each (a := 0) fun _ => spent_port _) fun _ => trivial) trivial,
      MoulinTables.Run.Local.leaves_bind (J := TidyAt) (leaves_ite h (leaves_map _ fun g => ?_)) fun r a => leaves_ite (leaves_seq _ fun _ => a) a⟩
    dsimp only [TidyAt]; split_ifs <;> exact h
  | start j y =>
    simp only [Layers.turn, Frame.turn]
    refine ⟨Spend.map (Spend.ite (Spend.map (spent_port _)) trivial),
      leaves_map' (J := TidyAt) (leaves_ite (leaves_map _ fun b => ?_) h) fun _ a => a⟩
    dsimp only [TidyAt]; split <;> exact h
  | collect j n ρ =>
    simp only [Layers.turn, Frame.turn]
    rcases s.runs j n with _ | r
    · exact ⟨trivial, h⟩
    refine ⟨Spend.map (Spend.map (spent_port _)), leaves_map' (J := TidyAt) (leaves_map _ fun o => ?_) fun _ a => a⟩
    cases o
    · exact h
    · exact fun l m o e => h l m o ((congrFun (congrFun (Keying.holds j _ s.desk.book).1 l) m).symm.trans e)
  | commit j a =>
    simp only [Layers.turn]
    refine ⟨Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ =>
      Spend.zero ?_ fun _ => Spend.zero (spent_send (l := .commit a) _ _ _ _ _ _ _ trivial) fun _ => trivial) trivial,
      leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) h⟩
    · have both (κ : Option L.Secret) (g l : p.Party) : (κ.elim (pure 0) fun κ => do
          let x : F.R.K ← L.ask (.part κ a g l false); let y : F.R.K ← L.ask (.part κ a g l true); pure fun b : Bool => if b then y else x).Spent (bigCost K) 0 := by
        cases κ; exacts [trivial, Spend.zero (spent_ask _ le_rfl) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ => trivial]
      exact Spend.zero (Spend.each (a := 0) fun _ => both ..) fun _ => Spend.zero (Spend.each (a := 0) fun _ => both ..) fun _ => trivial
    · show Tidy (ite _ _ _); split_ifs <;> exact h
  | engine z =>
    refine ⟨Spend.map (Spend.map ?_), leaves_map' (leaves_map _ fun _ => h) fun _ a => a⟩
    rcases z with z | z
    · exact spent_port _
    · refine spent_ask z ?_
      rcases z with ⟨_, _ | _ | _, _⟩ | _ | _ | _ <;> first | exact le_rfl | exact hx.2.elim
theorem late_turn (hN : p.N ≤ 256) {x : Two.Call p} (no : ∀ κ l i, x ≠ .plus κ l i) {s : St L} (h : Tidy s.1.desk.book) :
    (turnD G N key (.late x) s).Spent (cost' G K) (2 ^ 16) ∧ Leaves (fun r => Tidy r.2.1.desk.book) (turnD G N key (.late x) s) := by
  obtain ⟨s, k⟩ := s
  simp only [turnD]
  by_cases g : Late x ∧ s.desk.Admits x
  swap
  · rw [if_neg g]; exact ⟨trivial, h⟩
  rw [if_pos g]
  have J : Leaves (fun o => Tidy o.2 ∧ Sent o.2 x o.1) (shiftedD G (Book.step C C'.1 N x s.desk.book)) :=
    MoulinTables.Run.Local.leaves_via (tidy_step (.inl g.1) h) _
  simp only [Keying.note_eq g.1]
  refine ⟨spent_bind (b := 2 ^ 16 - 272) (spent_shifted G (spent_step g.1 no h)) J (fun r a => ?_) (by norm_num), MoulinTables.Run.Local.leaves_bind J fun r a => ?_⟩
  · rcases e : Keying.sends r.2 x r.1 with _ | ⟨j, l⟩
    · trivial
    · have t := sends_light a.1 a.2 e
      refine Spend.bind (spent_shifted G (spent_picks _ t)) (fun _ => Spend.map (Spend.via (spent_route G) (spent_send _ _ _ _ _ _ _ t))) ?_
      cases l <;> simp only [heavy] <;> omega
  · rcases Keying.sends r.2 x r.1 with _ | ⟨j, l⟩
    · exact a.1
    · exact leaves_seq _ fun _ => leaves_map _ fun _ => a.1
/-- Calls on digests, and the moves that `Tally.moves` counts. -/
def onRaw : Bytes ⊕ Digests.Move L → Bool | .inr (.inr (.inl _)) => true | _ => false
@[inherit_doc onRaw] def onMove : Bytes ⊕ Digests.Move L → Bool
  | .inr (.inl ⟨.key .., _⟩) | .inr (.inl ⟨.commit .., _⟩) | .inr (.inl ⟨.show .., _⟩) | .inr (.inl ⟨.late _, _⟩) | .inr (.inr (.inr _)) => true
  | _ => false
theorem host_step (hN : p.N ≤ 256) (x : Bytes ⊕ Digests.Move L) (s : St L) (h : Tidy s.1.desk.book) :
    (hostD G N key x s).Spent (cost' G K) ((onRaw x).toNat + 2 ^ 16 * (onMove x).toNat) ∧ Leaves (fun r => Tidy r.2.1.desk.book) (hostD G N key x s) := by
  have raw (z : Digests.Ask L) : (rawD G z).Spent (cost' G K) 1 := by rcases z with ⟨_ | _, _⟩ <;> exact Spend.call le_rfl
  rcases x with z | ⟨x, hx⟩ | ⟨t | u, ds⟩ | ⟨j, n, i, d⟩
  · exact ⟨Spend.map (spent_other G (by rintro (_ | _ | _ | ⟨_, _ | _, _⟩) _ e <;> cases e)), leaves_map _ fun _ => h⟩
  · cases x
    case late x =>
      have := late_turn (K := K) G N key hN (x := x) (by rintro κ l i rfl; exact hx.2) h
      exact ⟨Spend.mono this.1 (by simp only [onRaw, onMove, Bool.toNat_true, Bool.toNat_false]; omega), this.2⟩
    all_goals exact ⟨Spend.mono (Spend.via (spent_route G) (quiet_turn N key hx nofun h).1) (Nat.zero_le _), MoulinTables.Run.Local.leaves_via (quiet_turn (K := 0) N key hx nofun h).2 (routeD G)⟩
  · exact ⟨Spend.map (raw _), leaves_map _ fun _ => h⟩
  · cases u
    case shift => exact ⟨Spend.map (Spend.ite trivial (raw _)), leaves_map _ fun _ => h⟩
    all_goals exact ⟨Spend.map (raw _), leaves_map _ fun _ => h⟩
  · simp only [hostD, showsD]
    cases s.1.desk.sentAt j n i
    · exact ⟨trivial, h⟩
    · exact ⟨Spend.map (Spend.last (Spend.call (show 2 ≤ _ by simp only [onRaw, onMove, Bool.toNat_true, Bool.toNat_false]; omega)) fun _ => Spend.ite trivial trivial),
        leaves_map' (J := TidyAt) (leaves_seq _ fun _ => leaves_ite (tidy_still h j n i) h) fun _ a => a⟩
theorem moves_of {P : G.Player α} {c q} (h : L.Calls (G.plain P) c q) : P.Calls onMove c.moves := by
  refine calls_of_via ?_ h.moves
  rintro (z | ⟨x, hx⟩ | z | ⟨j, n, i, d⟩) k n e
  · exact e
  · cases x <;> exact e
  · exact ⟨Nat.zero_le _, e⟩
  · exact e

theorem weighed : Weighed := by
  intro p F C C' V L G N P c q r hN hP
  have all (K : ℕ) : (bodyD G N P).Spent (cost' G K) (r + 2 ^ 16 * c.moves) := by
    refine Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun w => Spend.last (Digest.Top.spent_inv (fun s : St L => Tidy s.1.desk.book) (fun x s h => (host_step G N key hN x s h).1)
      (fun x s h => (host_step (K := 0) G N key hN x s h).2) (Spend.add (Prog.Spent.of_calls (o := onRaw) ?_) (Spend.times _ (moves_of G (hP w).1))) _ fun _ _ _ e => nomatch e) fun u => ?_
    · refine (hP w).2.of_le ?_
      rintro (z | x | z | y) e <;> first | rfl | cases e
    · have e : (accepts hashed 55 key.pub.pk u.1.1 u.1.2 : F.Code L.Call L.Ans Prop) = (accepts call 55 key.pub.pk u.1.1 u.1.2).via hashed := by
        simp only [via_accepts', via_call]
      refine Spend.via (spent_route G) (Spend.last ?_ fun _ => trivial)
      rw [e]
      exact Spend.via (w := fun _ => 0) (g := hashed) (fun _ => Spend.call le_rfl) (Spend.none _ (fun _ => rfl) 0)
  have a := Digest.Top.calls_of_spent (o := Sum.elim (fun _ => false) (scheme G).stray) (all (r + 2 ^ 16 * c.moves + 1)) (by
    rintro (y | y) e
    · cases e
    · exact (Nat.lt_succ_self _).trans_eq (if_pos e).symm)
  refine ⟨a, spent_apart a (all 0) ?_⟩
  rintro (y | y) e
  exacts [rfl, (if_neg (by simpa using e)).symm]

end MoulinTables.Two.Run.Hashing
