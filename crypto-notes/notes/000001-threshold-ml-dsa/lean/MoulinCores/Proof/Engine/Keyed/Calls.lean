import MoulinCores.Proof.Engine.Keyed.Right
import MoulinCores.Proof.Engine.Keyed.Loops
import SeedEngine.Keyed.Proof.EachKey

/-! # Second kind on keys: the counts -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Message Table Desk Rings With look)
open Run.Frame Frame.Supply Enters Stack Loops
open Run.Swap (hosting inCode calls_hosting calls_port calls_aside calls_none onLeft few_aside few_serve few_less onRun onWire costs_translate)

/-- The label is that of a Release. -/
def releasing : Label → Bool | .release .. => true | _ => false
theorem calls_send {p : Profile} {R : Rings p} {Q : Type} {A : Q → Type} {o : Q ⊕ Table R → Bool} (ho : ∀ z, o (.inr z) = false) (c holds lead x y j) (l : Label)
    {pad : p.Party → With (R := R) Q A (l.Msg R)} {seed} {a : p.Party → ℕ} {b : ℕ} (hp : ∀ i, (pad i).Calls o (a i)) (hs : ∀ U, (seed U).Calls o b) :
    (send c holds lead x y j l pad seed).Calls o (∑ i, (if i = j then 0 else a i) + p.N.choose p.f * b * (releasing l).toNat) := by
  have pads : (each p.N fun i => if i = j then pure 0 else pad i).Calls o (∑ i, if i = j then 0 else a i) :=
    calls_each fun i => by split; exacts [trivial, hp i]
  have look' (z : Table R) : (look z : With (R := R) Q A _).Calls o 0 := Calls.call_zero (ho z) 0
  cases l
  case release a' v =>
    have n : Fintype.card (Sets p.Party p.f) = p.N.choose p.f := by rw [Fintype.card_finset_len, Fintype.card_fin]
    refine Calls.bind_le (calls_eachOf (k := b) fun U => Calls.ite trivial (hs U)) (fun P => (look' _).bind fun χ =>
      (pads.bind fun _ => Calls.pure _ 0).bind (b := 0) fun m => ?_) (by rw [n]; simp [releasing, add_comm])
    split
    exacts [(look' _).bind fun _ => (look' _).bind fun _ => Calls.pure _ 0, trivial]
  all_goals exact (pads.bind fun _ => Calls.pure _ 0).mono (by simp [releasing])

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (ν : Vec 5 Short → PMF Pair) (N : Counts)
theorem calls_padFor {Q : Type} {A : Q → Type} {o : Q → Bool} {f : (z : Pad p (F.Dg × p.Crew)) → Prog Q A (z.Val F.rings)} {a d n}
    (h : ∀ u, (f (a, u, d)).Calls o n) (l : Label) : (padFor (m := Prog Q A) f a d l).Calls o n := by cases l <;> exact h _
theorem calls_outer {o : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Bool} {x : Prog (K.Port B) (Port.Ans RB) α} {n} (h : x.Calls (fun c => o (.inl c)) n) :
    (outer L x).Calls (inCode o) n := calls_port (via_one (fun _ => Calls.call _) h)
/-- The moves that derive keys, that release, and that take any step after the message. -/
def derives : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → Bool | .inr (.inr _) => true | _ => false
@[inherit_doc derives] def releases : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → Bool | .inr (.inl (.late x _)) => isRelease x | _ => false
@[inherit_doc derives] def lates : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → Bool | .inr (.inl (.late ..)) => true | _ => false
/-- A class of moves of the underlying game. -/
def older (c : Bytes ⊕ F.Turn (K.Post B) → Bool) : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → Bool
  | .inl z => c (.inl z) | .inr (.inl x) => c (.inr x) | .inr (.inr _) => false
/-- The host of the run. -/
def running (key : Key) : (c : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turn L ν N key x s
theorem run_eq (P : Opened → Player K B RB (Bytes × Sig)) : run L ν N P = aside (fun _ => unif Out) (aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
    let r ← (P w).serve (running L ν N key) {}
    pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed, r.2.log)) := by
  unfold run
  congr! 7
  congr 1; funext c s; rcases c with _ | _ <;> rfl

/-- The calls of one move: those of the underlying game, `d` for a derivation, `a` for the pads of a message and `b` for each seed in a Release. -/
theorem calls_running {o : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Bool} {c : Bytes ⊕ F.Turn (K.Post B) → Bool} {d a b : ℕ}
    (old : ∀ key x s, (hosting ν N (K.barring B RB L.own) key x s).Calls (inCode fun c => o (.inl c)) (1 * (c x).toNat))
    (derive : ∀ j, (L.derive (RB := RB) j).Calls (fun c => o (.inl c)) d) (read : ∀ j k x, (K.read (RB := RB) j k x).Calls (fun c => o (.inl c)) b)
    (mark : Sym2 p.Party → ℕ) (pad : ∀ k z, (o (.inr (k, z))).toNat ≤ mark z.1) (pads : ∀ j, ∑ i, (if i = j then 0 else mark s(j, i)) ≤ a) (key : Key) (x s) :
    (running (RB := RB) L ν N key x s).Calls (inCode o)
      ((older c x).toNat + d * (derives x).toNat + a * (lates x).toNat + p.N.choose p.f * b * (releases x).toNat) := by
  have plain (y : F.Turn (K.Post B)) : (((turnWith ν N (K.barring B RB L.own) key y s.toHome).via fun
      | .inl (.inl c) => outer L (call c) | .inl (.inr z) => hashed z | .inr z => look z) : Code B RB L _).Calls (inCode o) (c (.inr y)).toNat := by
    refine via_one ?_ ((old key (.inr y) s.toHome).mono (Nat.one_mul _).le)
    rintro ((c | z) | z)
    exacts [calls_outer L (Calls.call c), Calls.call_zero rfl _, Calls.call_zero rfl _]
  rcases x with z | (z | ⟨_, _⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | j
  · exact (Calls.call_zero rfl _).map
  rotate_right 3
  · simp only [running, turn]
    refine Calls.ite (Calls.bind_le (a := 0) (b := a + p.N.choose p.f * b * (isRelease x).toNat)
      (calls_none (by rintro (z | z); exacts [Calls.call_zero rfl 0, trivial]) _ 0) (fun r => ?_) (by simp [lates, releases])) trivial
    split
    · next j l req h =>
      obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      refine Calls.bind_le (b := 0) (calls_send (a := fun i => mark s(j, i)) (b := b) (fun _ => rfl) _ _ _ _ _ j l
        (fun i => calls_padFor (fun u => calls_port ((Calls.call _).mono (pad _ _))) l) fun U => (calls_outer L (read ..)).map) (fun _ => trivial) ?_
      have : (releasing l).toNat ≤ (isRelease x).toNat := by
        cases l
        case release => rw [(note_some e).2 _ _ rfl]; rfl
        all_goals exact Nat.zero_le _
      exact (Nat.add_zero _).le.trans (add_le_add (pads j) (Nat.mul_le_mul_left _ this))
    · trivial
  · exact ((plain _).mono (by simp [older, add_assoc])).map
  · simp only [running, turn]
    exact Calls.ite ((calls_outer L (derive j)).mono (by simp [derives, lates, releases])).map trivial
  all_goals exact ((plain _).mono (by simp [older, add_assoc])).map
theorem calls_run {o : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Bool} {c : Bytes ⊕ F.Turn (K.Post B) → Bool} {d a b : ℕ}
    (h : ∀ key x s, (running (RB := RB) L ν N key x s).Calls (inCode o)
      ((older c x).toNat + d * (derives x).toNat + a * (lates x).toNat + p.N.choose p.f * b * (releases x).toNat))
    {P : Opened → Player K B RB (Bytes × Sig)} {n₀ n₁ n₂ n₃ : ℕ} (h₀ : ∀ w, (P w).Calls (older c) n₀) (h₁ : ∀ w, (P w).Calls derives n₁)
    (h₂ : ∀ w, (P w).Calls lates n₂) (h₃ : ∀ w, (P w).Calls releases n₃) : (run L ν N P).Calls o (n₀ + d * n₁ + a * n₂ + p.N.choose p.f * b * n₃) := by
  rw [run_eq]
  refine calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.bind_le (b := 0)
    (Calls.serve_sum (univ : Finset (Fin 4)) ![older c, derives, lates, releases] ![1, d, a, p.N.choose p.f * b] (m := ![n₀, n₁, n₂, n₃])
      (fun x s => (h key x s).mono (by simp [Fin.sum_univ_four])) (fun i _ => ?_) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by simp [Fin.sum_univ_four])))
  fin_cases i
  exacts [h₀ w, h₁ w, h₂ w, h₃ w]

variable {P : Opened → Player K B RB (Bytes × Sig)} {h h' u m n b c r : ℕ} (hP : ∀ w, Keyed.Calls (P w) h h' u m n b c r)
include hP
theorem few_derives (w) : (P w).Calls derives c := (hP w).derives.of_le (by rintro (_ | _ | _) e <;> exact e)
theorem few_lates (w) : (P w).Calls lates m :=
  (hP w).moves.of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> first | rfl | cases e)
theorem few_releases (w) : (P w).Calls releases r := (hP w).releases.of_le (by
  rintro (_ | (_ | _ | _ | _ | _ | _ | ⟨_ | _ | ⟨_, x⟩ | _ | _, _⟩ | _) | _) e <;> try cases e
  cases x <;> first | rfl | cases e)
/-- The calls of the game in a class. -/
theorem calls_game (k : Class (B := B) K) {n₀} (h₀ : ∀ w, (P w).Calls (older (onMove K k)) n₀) :
    (game L ν N P).Calls (onPort K k.mark) (n₀ + reads p c r * (streams k).toNat) := by
  refine Calls.map (via_one (o := Sum.elim (onPort K k.mark) fun _ => false) (by rintro (z | z); exacts [Calls.call z, trivial]) ?_)
  refine (calls_run L ν N (calls_running L ν N (c := onMove K k) (a := 0) (fun key => calls_hosting N _ (fun _ _ _ => class_store K k ..) (class_result K k)
    (class_draw K k) (class_start K k) (class_barred k _) key) (class_derive k _) (class_read k) (fun _ => 0) (fun _ _ => le_rfl) (by simp))
    h₀ (few_derives hP) (few_lates hP) (few_releases hP)).mono (le_of_eq ?_)
  unfold reads; ring
theorem few_game : Few (taken K) b (game L ν N P) ∅ := by
  let o : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Bool := fun | .inl (.top (.inr (.run (.start ..)))) => true | _ => false
  let g := onLeft (U := fun z : L.Key × Pad p (F.Dg × p.Crew) => z.2.Val F.rings) (taken (RB := RB) K)
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) g)
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((((_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _) | _ | _) | _) | _) | _ <;> first | rfl | cases h
  refine few_via (g := g) (by rintro (z | z) S k hk; exacts [hk, few_less (hk _)]) _ ?_
  rw [run_eq]
  refine few_aside _ (few_aside _ fun key w => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hP w).names _)
  let st : Bytes ⊕ F.Turn (K.Post B) → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : older st c = false) := Few.bind ho
    ((calls_running L ν N (o := o) (c := st) (d := 0) (a := 0) (b := 0) (fun key => calls_hosting N _ (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.ite trivial (Calls.call_zero rfl _)) key)
      (fun _ => Calls.bind_le (a := p.N * 0) (b := 0) (Calls.each fun _ => by exact Calls.call_zero rfl 0) (fun _ => trivial) le_rfl) (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ => 0) (fun _ _ => le_rfl) (by simp) key c s).mono (by simp [h])) fun r => few_less (hk r)
  rcases c with z | (z | ⟨_, _⟩ | j | ⟨j, x | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | j
  case inr.inl.start.inl =>
    simp only [running, turn, turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
  case inr.inl.start.inr => exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl
/-- A move asks for at most one pad of a pair. -/
theorem calls_bare (opens) (Z : K.setup.Simulator B RB) (out) (a : Sym2 p.Party) :
    (bare X L ν N opens Z out P).Calls (Sum.elim (fun _ => false) fun z => z.1 = a) m := by
  let o : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Bool := Sum.elim (fun _ => false) fun z => z.2.1 = a
  have e : (run L ν N P).Calls o m := by
    refine (calls_run L ν N (calls_running L ν N (o := o) (c := fun _ => false) (d := 0) (a := 1) (b := 0)
      (fun key x s => (Calls.none _ _).of_le (by rintro ((_ | _) | _) e <;> exact e)) (fun _ => Calls.none _ _) (fun _ _ _ => Calls.none _ _)
      (fun b => (decide (b = a)).toNat) (fun _ _ => le_rfl) fun j => ?_) (n₀ := 0)
      (fun _ => (Calls.none _ _).of_le (by rintro (_ | _ | _) e <;> exact e)) (few_derives hP) (few_lates hP) (few_releases hP)).mono (by simp)
    refine (sum_le_sum (g := fun i => if s(j, i) = a then 1 else 0) fun i _ => by split_ifs <;> simp_all).trans ?_
    rw [← card_filter, card_le_one]
    exact fun x hx y hy => Sym2.congr_right.1 ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  refine Calls.map (Calls.sample_bind fun w => Calls.map (serve_one (o := Sum.elim (fun _ => false) fun z : Pad p (F.Dg × p.Crew) => z.1 = a) ?_ (via_one ?_ e) _))
  · rintro (c | z) s
    exacts [via_none (fun _ => Calls.call_zero rfl 0) _ _, (Calls.call _).map]
  · rintro (c | z)
    exacts [Calls.call_zero rfl _, Calls.ite (Calls.call _) trivial]
omit hP

variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (u' v w : ℕ)
/-- The price of a move. -/
def priced : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → ℕ | .inl _ => u' | .inr (.inl x) => onPosts K u' v w (.inr x) | .inr (.inr _) => 0
theorem costs_down (l : K.Lots Z) {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) {k} (h : Costs (onRun u' v w) ((x.serve (K.stack X opens Z l) s.1).via
    (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))) k) :
    Costs (onRun u' v w) (Keyed.down X opens Z l x s) k := by
  unfold Keyed.down
  exact Costs.map (costs_noting (fun (t : F.Track C C') c a => t.see c a) h _)
set_option maxHeartbeats 800000 in
theorem costs_relay (l : K.Lots Z) (c s) : Costs (onRun u' v w) (Keyed.relay X L opens Z l c s) (priced u' v w c) := by
  have act (z) : Costs (onRun (F := F) (C := C) (C' := C') u' v w) (move (.inr (.engine z))) ((4 * u' + F.perMove * w) * (isEnter z).toNat) := Costs.call le_rfl
  rcases c with z | (z | _ | j | ⟨j, x⟩ | _ | _ | ⟨x, _⟩ | z) | j
  rotate_left 3
  · refine costs_down X opens Z u' v w l (call (R := Port.Ans RB) (.draw j)) s ?_
    rw [serve_call, stack_draw]
    split
    exacts [via_map .. ▸ Costs.map (Costs.call le_rfl), trivial]
  · refine costs_down X opens Z u' v w l (K.run (.start j x 0)) s ?_
    have e : (K.run (.start j x 0)).serve (K.stack X opens Z l) s.1 = K.stack X opens Z l (.top (.inr (.run (.start j x 0)))) s.1 := serve_call ..
    rw [e, stack_start, via_bind, via_call]
    refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    cases a
    exacts [trivial, via_map .. ▸ Costs.map (costs_moves act (started_quiet K X Z l (fun _ _ => rfl) ..) (started_quiet K X Z l (fun _ h => h) ..))]
  rotate_left 2
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · exact costs_down X opens Z u' v w l ((K.barring B RB L.own).pass z) s
      (costs_moves act (barred_calls X opens Z l _ z s.1).1 (barred_calls X opens Z l _ z s.1).2)
  · exact Costs.map (costs_down X opens Z u' v w l (L.derive j) s
      (costs_moves (k := 0) act (derive_quiet X opens Z l _ _ j s.1) (derive_quiet X opens Z l _ _ j s.1)))
  all_goals exact Costs.map (Costs.call le_rfl)
theorem costs_through {P : Player K B RB α} {n} (h : Costs (priced u' v w) P n) : Costs (onRun u' v w) (through X L opens Z P) n := by
  rw [Keyed.through_eq]
  exact fun l _ => Costs.map (Costs.serve (costs_relay X L opens Z u' v w l) h _)
end MoulinCores.Run.Keyed
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Keyed Stack Swap

theorem keyedCalls : KeyedCalls := fun p F C C' K X L N B RB opens Z h h' u m n b c r => by
  refine ⟨fun ν P hP => ?_, fun α P hP => ?_⟩
  · have := counted K (G := Keyed.game L ν N P) (u := u) (m := m + reads p c r) (n := n + reads p c r) (b := b)
      (fun | .hashes => 0 | .raw => u | .brings => n + reads p c r | .sends _ => 0 | _ => m + reads p c r) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (few_game L ν N hP)
    · exact ⟨this.1, this.2, fun o q hq => calls_joint K (o := (Class.sends o).mark) (fun _ _ _ => rfl) (calls_game L ν N hP (.sends o) fun w =>
        (hq w).of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)),
        fun a => (SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ _ _ _ _ a _ m).2.1 ((calls_bare X L ν N hP opens Z _ a).of_le
          (by rintro (_ | _) e; exacts [e, by simpa using e]))⟩
    intro k hk
    cases k
    case sends => exact absurd rfl (hk _)
    case hashes => exact calls_game L ν N hP _ fun w => (Prog.Calls.none _ 0).of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)
    case raw => exact calls_game L ν N hP _ fun w => (hP w).raw.of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)
    case brings => exact (calls_game L ν N hP _ fun w => (hP w).starts.of_le
      (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)).mono (by simp [Loops.streams])
    all_goals exact (calls_game L ν N hP _ fun w => (hP w).moves.of_le
      (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _) | _) e <;> first | exact e | rfl | cases e)).mono (by simp [Loops.streams])
  · have k (u v w) : Costs (onWire u v w) (Frame.translate N X (through X L opens Z P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
      costs_translate N X u v w (Keyed.costs_through X L opens Z u v w
        (((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _)).mono
          (by rintro (z | (z | _ | _ | _ | _ | _ | _ | z) | _) <;> simp [priced, onPosts]) le_rfl))
    refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
    all_goals rintro (z | z | _) <;> simp [onWire]

end MoulinCores.Run
