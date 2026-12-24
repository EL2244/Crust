import Graupel.Keygen.Links.Witness.JoinedPlan
import MoulinUnaided.Proof.Active.ChainPath
/-! # From the path through all rounds to a positive chance, under uniform keys and under keys from the KEM -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.Played
open KeyChain (Plan InnerAns)
open Crossed (Side Free gate held held_get)

theorem walk_each {Q β σ : Type} {R : Q → Type} {h : MoulinUnaided.Played.Host R σ} : ∀ {n : ℕ} {f : Fin n → Prog Q R β} (I : ℕ → σ → Prop),
    (∀ (i : Fin n) s, I i s → ∃ b s', Walk h (f i) s b s' ∧ I (i + 1) s') → ∀ s, I 0 s → ∃ v s', Walk h (each n f) s v s' ∧ I n s'
  | 0, _, _, _, s, i => ⟨_, s, .ret _ _, i⟩
  | _ + 1, _, I, step, s, i => by
    obtain ⟨b, s₁, w, i₁⟩ := step 0 s i
    obtain ⟨v, s₂, w', i₂⟩ := walk_each (fun k => I (k + 1)) (fun k => step k.succ) s₁ i₁
    exact ⟨_, s₂, w.bind (w'.bind (.ret _ _)), i₂⟩

/-! ## The exchange of all pairs -/
section
variable {O M K₀ K X Y Z : Type} {RO : O → Type} {RM : M → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} {N : ℕ}
theorem right_all (h : σ.n * κ.failure < 1) :
    ∃ w ∈ (drawAll (κ := κ) (σ := σ)).support, ∀ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2 := by_contra fun n => by
  have := (mean_ind_mono (drawAll (κ := κ) (σ := σ)) (E := fun _ => True) fun w m _ => by
    by_contra c; exact n ⟨w, m, fun a => not_not.1 fun e => c ⟨a, mem_univ a, e⟩⟩).trans
    (mean_ind_exists_le univ _ fun a w => κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 ≠ (w.2 a).2)
  simp only [fails, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [mean_const, show ind True = 1 by simp [ind], ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.one_le_ofReal] at this
  linarith
variable (side : Fin N → Fin N → Side π) (a : Fin N → Fin N → Fin σ.n)
/-- Party i gets the capsule of its peer j, and all parties do so in turn. -/
def turn (i j : Fin N) : Prog (M ⊕ Crossed.Asks π κ σ Z) (Two RM (Crossed.Asks.Ans π κ σ Z K)) Unit :=
  if i = j then pure () else .ask (.inr (.inl (.send (a j i)))) fun c => .ask (.inr (.inr (side i j, a i j, σ.host (a j i), c))) .ret
def exchange : Prog (M ⊕ Crossed.Asks π κ σ Z) (Two RM (Crossed.Asks.Ans π κ σ Z K)) (Fin N → Fin N → Unit) :=
  each N fun i => each N (turn side a i)
variable [Inhabited Y] [AddCommGroup K] (o : (z : O) → RO z) (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K)
  (hashed : π.H → X) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (party : Fin σ.U → π.Id)
/-- The real keys on the draw w, and the gate above them. -/
def keysOn : MoulinUnaided.Played.Host (InnerAns κ σ RO Z K (Crossed.Use π κ σ) Y) Unit := fun y t r t' =>
  Walk (still o) (Crossed.keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t'
abbrev gateOn := MoulinUnaided.Played.atop (keysOn o F₀ F hashed w) (gate party)
/-- What party i holds for its peer j, and the key of a pair. -/
def holding (i j : Fin N) : Crossed.Held κ σ := held (side i j) (a i j) (σ.host (a j i)) (w.2 (a i j)).1 (w.2 (a j i)).1
def pairKey (s : π.S) (x y : Fin σ.n) : K := F₀ (w.2 x).2 (.inr (.inr (π.origin s, false, (w.2 x).1, (w.2 y).1))) +
  F₀ (w.2 y).2 (.inr (.inr (π.origin s, true, (w.2 x).1, (w.2 y).1)))
variable {side a o F₀ F hashed w party}
theorem exchanged {num : Fin N → π.Id} (inj : Injective num) (own : ∀ i j, (side i j).owner = num i ∧ (side i j).peer.owner = num j)
    (ha : ∀ i j, i ≠ j → party (σ.host (a i j)) = num j ∧ ∀ i' j', i' ≠ j' → a i j = a i' j' → i = i')
    {H : MoulinUnaided.Played.Host (Two RM (Crossed.Asks.Ans π κ σ Z K)) _}
    (hH : ∀ z s r s', gateOn o F₀ F hashed w party (.inl (.inr z)) s r s' → H (.inr z) s r s') :
    ∃ v T, Walk H (exchange side a) ((fun _ => none, False), ()) v ((T, False), ()) ∧ ∀ i j, i ≠ j → T (side i j) = some (holding side a w i j) := by
  let I (m k : ℕ) (u : (Crossed.Holds π κ σ × Prop) × Unit) : Prop := let D (i j : Fin N) := i ≠ j ∧ (i.val < m ∨ i.val = m ∧ j.val < k)
    u.1.2 = False ∧ (∀ i j, D i j → u.1.1 (side i j) = some (holding side a w i j)) ∧
      ∀ s p, u.1.1 s = some p → ∃ i j, D i j ∧ s = side i j ∧ p = holding side a w i j
  have same {m k m' k' u} (e : ∀ i j : Fin N, i ≠ j → ((i.val < m ∨ i.val = m ∧ j.val < k) ↔ (i.val < m' ∨ i.val = m' ∧ j.val < k')))
      (h : I m k u) : I m' k' u := ⟨h.1, fun i j d => h.2.1 i j ⟨d.1, (e i j d.1).2 d.2⟩, fun s p q =>
    (h.2.2 s p q).imp fun i => .imp fun j d => ⟨⟨d.1.1, (e i j d.1.1).1 d.1.2⟩, d.2⟩⟩
  have sides {i j i' j'} (e : side i j = side i' j') : i = i' ∧ j = j' :=
    ⟨inj ((own i j).1.symm.trans (e ▸ (own i' j').1)), inj ((own i j).2.symm.trans (e ▸ (own i' j').2))⟩
  suffices step : ∀ (i j : Fin N) s, I i j s → ∃ b s', Walk H (turn side a i j) s b s' ∧ I i (j + 1) s' by
    obtain ⟨v, ⟨⟨T, _⟩, _⟩, m, rfl, all, -⟩ := walk_each (f := fun i => each N (turn side a i)) (I · 0) (fun i s h =>
      (walk_each (I i) (step i) s h).imp fun _ => .imp fun _ q => ⟨q.1, same (k := N) (fun _ j _ => by have := j.2; omega) q.2⟩)
      ((fun _ => none, False), ()) ⟨rfl, fun _ _ d => by omega, nofun⟩
    exact ⟨v, T, m, fun i j n => all i j ⟨n, .inl i.2⟩⟩
  intro i j s h
  by_cases e : i = j
  · exact ⟨(), s, by rw [turn, if_pos e]; exact .ret _ _, same (fun i' j' n => by have : i'.val ≠ j'.val := fun c => n (Fin.ext c); omega) h⟩
  obtain ⟨⟨T, _⟩, _⟩ := s
  obtain ⟨rfl, h₁, h₂⟩ := h
  have free : Free party T (side i j) (a i j) (σ.host (a j i)) := by
    refine ⟨Option.eq_none_iff_forall_ne_some.2 fun p q => ?_, (ha j i (Ne.symm e)).1.trans (own i j).1.symm, (ha i j e).1.trans (own i j).2.symm,
      fun c => e (inj ((ha j i (Ne.symm e)).1.symm.trans (c ▸ (ha i j e).1))), fun s p q c => ?_⟩
    · obtain ⟨_, _, d, c, -⟩ := h₂ _ p q
      obtain ⟨rfl, rfl⟩ := sides c
      omega
    · obtain ⟨i', j', d, -, rfl⟩ := h₂ s p q
      obtain rfl := (ha i' j' d.1).2 i j e c
      obtain rfl := inj ((ha i' j' d.1).1.symm.trans ((congrArg (fun x => party (σ.host x)) c).trans (ha i' j e).1))
      omega
  refine ⟨(), ((update T (side i j) (holding side a w i j), False), ()), ?_, rfl, fun i' j' d => ?_, fun s p q => ?_⟩
  · rw [turn, if_neg e]
    refine .ask (w.2 (a j i)).1 ((T, False), ()) (hH _ _ _ _ (.ask _ () (.ret _ _) (.ret _ _))) (.ask () _ (hH _ _ _ _ ?_) (.ret _ _))
    simp only [MoulinUnaided.Played.atop, gate, if_pos free]
    exact .ask _ () (.ret _ _) (.ret _ _)
  · by_cases c : side i' j' = side i j
    · obtain ⟨rfl, rfl⟩ := sides c; exact update_self ..
    · refine (update_of_ne c ..).trans (h₁ i' j' ⟨d.1, by_contra fun n => c ?_⟩)
      rw [show i' = i from Fin.ext (by omega), show j' = j from Fin.ext (by omega)]
  · rcases held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    · exact ⟨i, j, ⟨e, by omega⟩, rfl, rfl⟩
    · exact (h₂ s p q).imp fun _ => .imp fun _ d => ⟨⟨d.1.1, by omega⟩, d.2⟩
/-- Both sides of a session read one stream. -/
theorem reads_pair (right : ∀ a, κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2) {T : Crossed.Holds π κ σ} {s x y l z} (b : Bool)
    (lo : T (s, false) = some ⟨x, σ.host y, (w.2 x).1, (w.2 y).1⟩) (hi : T (s, true) = some ⟨y, σ.host x, (w.2 x).1, (w.2 y).1⟩)
    (root : π.root z = some (s, false)) :
    gateOn o F₀ F hashed w party (.inr (b, z)) ((T, l), ()) (F (pairKey F₀ w s x y) (.inl (hashed z))).1 ((T, l), ()) := by
  cases b
  · simp only [MoulinUnaided.Played.atop, gate, root, lo, Option.bind_some, Option.map_some]
    refine Walk.ask (h := keysOn o F₀ F hashed w) _ () ?_ (.ret _ _)
    show Walk _ (pure (Crossed.stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host y)).2 (w.2 y).1) _) s false z)) _ _ _
    rw [right]; exact .ret _ _
  · simp only [MoulinUnaided.Played.atop, gate, root, hi, Option.bind_some, Option.map_some]
    refine Walk.ask (h := keysOn o F₀ F hashed w) _ () ?_ (.ret _ _)
    show Walk _ (pure (Crossed.stream F hashed (_ + F₀ (κ.decaps (w.1 (σ.host x)).2 (w.2 x).1) _) s false z)) _ _ _
    rw [right, add_comm]; exact .ret _ _
theorem real_walk [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (hw : w ∈ (drawAll (κ := κ) (σ := σ)).support)
    {D : Crossed.Reader π κ σ O RO Z K Y} {T} (m : Walk (gateOn o F₀ F hashed w party) D ((fun _ => none, False), ()) True ((T, False), ())) :
    Walk (still o) (Crossed.real party F₀ F hashed D) () True () := by
  have g := (Walk.serve m).map fun r => r.1 ∧ ¬ r.2.2
  rw [show (True ∧ ¬ False) = True from eq_true ⟨trivial, id⟩] at g
  rw [Crossed.real_eq]
  exact .draw w hw (Walk.via g)
end

/-! ## The two games -/
variable {T N R : ℕ} {J : Joint (Program.setup T N ∅ R)} {c : Coins}
theorem owned_pos (e : ∀ k x, J.own k x = c) {Y : Prog (Outer J) Outer.Ans Prop} (m : Walk (still (answers J c)) Y () True ()) :
    0 < (Env.random Public.dist).Pr (owned Y) := by
  refine Walk.pos (g := shown) (fun z => ?_) (Played.keyed (Walk.via (m.mono fun z _ r _ q => ?_)))
  · rcases z with (z | _ | _ | _) | z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
  · cases q
    rcases z with z | y
    · exact .ask _ () rfl (.ret _ _)
    · cases y <;> exact .ask c () (e _ _).symm (by first | exact .ret _ _ | exact (congrArg (Walk _ _ ()  · ()) (e _ _)).mp (.ret _ _))
/-- The side of party i toward its peer j. -/
def sideOf (J : Joint (Program.setup T N ∅ R)) (i j : Fin N) : Side J.plan := ((named J, min i j, max i j), decide (j < i))
theorem owners (i j : Fin N) : (sideOf J i j).owner = i ∧ (sideOf J i j).peer.owner = j := by
  rcases lt_or_ge j i with l | l
  · simp [sideOf, Side.owner, Side.peer, l, l.le]
  · simp [sideOf, Side.owner, Side.peer, l, l.not_gt]
theorem reached_of (core : Core) (capped : Capped) (quiet : ∃ c, Quiet c) : Reached := fun T N R J E F Q n msg h hQ hn hR => by
  obtain ⟨c, q⟩ := quiet
  refine ⟨fun _ _ => c, ?_⟩
  intro J
  have e (k x) : J.own k x = c := rfl
  clear_value J
  refine ⟨⟨owned_pos e (Played.keyed (Walk.via (core T N R J E F Q n msg h hQ hn _ _ _ _ _ () () c (fun _ => default) q
    ⟨fun z => .ask _ () rfl (.ret _ _), fun b x i j _ root => ?_⟩ (pure ()) () (.ret _ _)))),
    capped T N R J E F Q n msg hR _ _ _ (pure ()) trivial⟩, fun K₀ κ σ _ _ _ party G a ha _ hf => ⟨?_, ?_⟩⟩
  · show Walk _ ((J.plan.root x).elim _ _) _ _ _
    rw [root]; exact .ask _ () rfl (.ret _ _)
  · obtain ⟨w, hw, right⟩ := right_all hf
    obtain ⟨v, U, m, all⟩ := exchanged (o := answers J c) (F₀ := OnKem.half party G) (F := J.prf) (hashed := J.flat) (w := w)
      (RM := Asking (J.face (fun _ => True) F Q) J.engine) injective_id owners ha
      (H := fun | .inl _ => fun _ _ _ => False | .inr z => gateOn (answers J c) (OnKem.half party G) J.prf J.flat w party (.inl (.inr z)))
      fun _ _ _ _ => id
    refine owned_pos e (real_walk hw (core T N R J E F Q n msg h hQ hn _ _ _ _ _ _ ((U, False), ()) c
      (fun p => pairKey (OnKem.half party G) w (named J, p) (a p.1 p.2) (a p.2 p.1)) q
      ⟨fun z => .ask _ () (.call rfl) (.ret _ _), fun b x i j l root => reads_pair right b ?_ ?_ root⟩ (exchange (sideOf J) a) v
      (m.mono fun z _ _ _ => by cases z <;> exact id)))
    · simpa [sideOf, holding, held, l.le, l.not_gt] using all i j l.ne
    · simpa [sideOf, holding, held, l.le, l] using all j i l.ne'
  · refine capped T N R J E F Q n msg hR _ _ _ (exchange (sideOf J) a) ((Prog.Calls.each fun i => Prog.Calls.each (a := 0) fun j => by
      exact .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).mono (by simp))
end Graupel.Keygen.Links.Control
