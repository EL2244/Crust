import Cost.Proof.StepPick
import MoulinHelped.Adaptive.Counted.Proof.BookDraw
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.GameKey
import MoulinHelped.Counted.Proof.Programs.BoxRun
import MoulinHelped.Counted.Proof.Programs.TopJoin
/-! # The certificate of the book -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
open Stored (Book Note)
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v t : Val} {c c' c'' : Code} {m m' m'' β π : ℕ} {φ : Fees} {b : Book G} {I : SessionId G} {no : ℕ}

namespace Books
abbrev kept : Cost.Rep (SessionId G → Option (Coins G)) := keyedBy Seated rkey fun I => maybe (coinsAt I.1)
/-- The draws by the key of the session, and the records by number. -/
def booked : Cost.Rep (Book G) := fun b w => kept (fun I => b.coins.lookup I) w.fst ∧ table (maybe moved) b.marks w.snd
theorem ev_booked {l f} (h : Ev E v (fun I : SessionId G => List.lookup I l) kept c m) (h' : Ev E v f (table (maybe moved)) c' m') :
    Ev E v ⟨l, f⟩ booked (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
theorem ev_kept {f f' : SessionId G → Option (Coins G)} {y} (h : Ev E v f kept c m) (h' : Ev E v I rid c' m') (h'' : Ev E v y (maybe (coinsAt I.1)) c'' m'')
    (e : ∀ J, f' J = if J = I then y else f J) : Ev E v f' kept (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * 2 ^ 30 + 3) :=
  keyedBy.put h (h'.as fun _ u => u.2.1) h'' (fun _ p => rkey_inj (h'.fact fun _ u => u.1) p) (by rw [e, if_pos rfl]) fun z _ g => by rw [e, if_neg g]
theorem lookup_changed (g : Coins G → Coins G) (J : SessionId G) : ∀ l : List (SessionId G × Coins G),
    (l.map fun y => if y.1 = I then (I, g y.2) else y).lookup J = if J = I then (l.lookup I).map g else l.lookup J
  | [] => by simp
  | (K, x) :: l => by
    have := lookup_changed g J l
    by_cases e : K = I <;> by_cases e' : J = K <;> by_cases e'' : J = I <;> simp_all [List.lookup_cons, beq_false_of_ne]
theorem box_size {x u} (h : (boxPort β φ).call x (.inl u)) : u.size ≤ 2 ^ 29 + 8 * β := by
  obtain ⟨_, ⟨⟩, h, -⟩ := h
  cases x with
  | ora z =>
    have := h.2.2
    rw [size_split (.inr (by rw [h.2.1]; cases z <;> exact Val.noConfusion)), h.1]; simp only [size_num, Nat.size_zero, big] at *; omega
  | key c => rw [h]; exact le_trans (by cases c <;> decide) (Nat.le_add_right ..)
  | under κ y =>
    obtain ⟨a, w, rfl, p, p'⟩ := h
    have := p.2; have := MoulinHelped.Counted.Programs.Box.stepCall_size p'
    simp only [size_tuple, List.map, List.sum_cons, List.sum_nil, List.length, size_num, sizes]; omega
theorem ex_passed {x u} (h : (boxPort β φ).call x (.inl u)) : Cost.Ex E δ (atop E (boxPort β φ)) (pair u t) (call (.inl x)) ((boxPort β φ).reply x)
    (.comp .ask .fst) (1 + (2 ^ 29 + 8 * β) + ((boxPort β φ).fee x + 70) + 1) :=
  Ex.call (J := atop E (boxPort β φ)) (x := .inl x) (r := fun _ w => w = u) (h := ⟨_, _, rfl, rfl, le_rfl⟩) (a := ⟨fun _ e => e ▸ ⟨h, box_size h, le_rfl⟩⟩)

theorem ev_part {α} {r : Cost.Rep α} {z : α} (i : ℕ) (p : r z (place i v)) : Ev E (pair v t) z r (.comp (placeCode i) .fst) (2 * i + 3) :=
  (Ev.inRound ⟨_, _, run_place i _, p, le_rfl⟩).le (by omega)
theorem ev_coins (h : booked b t) : Ev E (pair v t) (fun I => b.coins.lookup I) kept (.comp .fst .snd) 3 := ⟨_, _, rfl, h.1, le_rfl⟩
theorem ev_marks (h : booked b t) : Ev E (pair v t) b.marks (table (maybe moved)) (.comp .snd .snd) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
theorem ev_marked {f : ℕ → Option (Moved G)} {y} (h : Ev E v f (table (maybe moved)) c m) (h' : Ev E v no cnt c' m') (h'' : Ev E v y (maybe moved) c'' m'') :
    Ev E v (update f no y) (table (maybe moved)) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * 301 + 3) :=
  table.put h h' h'' (update_self ..) fun _ e => update_of_ne e ..
theorem ev_maybe {α} {r : Cost.Rep α} {x : α} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) := inferInstance
theorem ev_done (h : Ev E v b booked c m) : Ev E v ((), b) (Cost.both any booked) (.pair .id c) (1 + m + 1) := ev_pair (ev_id trivial) h

theorem recoin_made : Made (2 ^ 8) fun g => ∀ (G : Setup) E (b : Book G) (I : SessionId G) e w a x y t, rid I a → dithsAt I.1 e x → widesAt I.1 w y →
    booked b t → Ev E (pair (tuple [num 5, a, x, y]) t)
      { b with coins := b.coins.map fun y => if y.1 = I then (I, { y.2 with dith := e, wide := w }) else y } booked g (2 ^ 33) :=
  ⟨_, fun G E b I e w a x y t ha hx hy ht => Ev.le (ev_booked (ev_kept (ev_coins ht) (ev_part 1 ha)
    (Ev.caseOption (·.map fun ω : Coins G => { ω with dith := e, wide := w }) (ev_byRid (ev_coins ht) (ev_part 1 ha)) evNone fun z => ev_maybe
      (ev_six (ev_part 2 hx).inRound (ev_part 3 hy).inRound ((ev_snd z.ok).place 2 fun _ p => p.2.2.1) ((ev_snd z.ok).place 3 fun _ p => p.2.2.2.1)
        ((ev_snd z.ok).place 4 (y := z.a) (r' := fun ω u => I.1.attempts ≠ 0 → ∀ h : Party G, I.1.parties.min = some h → table (pairs 70) (ω.R h) u)
          fun _ p => p.2.2.2.2.1) ((ev_snd z.ok).place 5 (y := z.a) (r' := fun ω u => I.1.attempts ≠ 0 → ∀ j ∈ I.1.signers,
            table (table (spareAt I.1.afterCommit)) (ω.round j) (u.get (code j).path)) fun _ p => p.2.2.2.2.2)
          fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => ⟨p₀, p₁, p₂, p₃, p₄, p₅⟩))
    fun J => lookup_changed (fun ω => { ω with dith := e, wide := w }) J b.coins) (ev_marks ht)) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem bump_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (b : Book G) (no : ℕ) x a y t, cnt no a → keep x y → Quiet x → booked b t →
    Ev E (pair (tuple [num 8, a, y]) t) { b with marks := update b.marks no ((b.marks no).map fun y =>
      { y with total := y.total + x, secret := y.secret + x }) } booked g (2 ^ 40) :=
  ⟨_, fun G E b no x a y t ha hy hx ht => by
    have add {v c m} {o : OutputShares} (h : Ev E (pair (pair (tuple [num 8, a, y]) t) v) o keep c m) :=
      call2 (f := (· + ·)) (addK.spec E) h (ev_part 2 hy).inRound
    exact Ev.le (ev_booked (ev_coins ht) (ev_marked (ev_marks ht) (ev_part 1 ha)
      (Ev.caseOption (·.map fun y : Moved G => { y with total := y.total + x, secret := y.secret + x }) (table.get (ev_marks ht) (ev_part 1 ha)) evNone
        fun z => ev_maybe (((add ((ev_snd z.ok).place 0 fun _ p => p.1)).two ((add ((ev_snd z.ok).place 1 fun _ p => p.2.1)).two
          (((ev_snd z.ok).place (y := z.a.own) 2 fun _ p => p.2.2.1).two (((ev_snd z.ok).place (y := z.a.first) 3 fun _ p => p.2.2.2.2.2).two evEnd)))).as (by
            rintro _ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, p'', _, _, rfl, p₃, rfl⟩
            exact ⟨p, p', p'', by have := p.1; have := p'.1; have := p''.1.2; have := p₃.1; simp only [Val.size, sizes]; omega,
              fun τ g => by simp [z.ok.2.2.2.2.1 τ g, hx τ g], p₃⟩))))) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem fresh_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 7) fun g => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R)
    (b : Book G) (I : SessionId G) a t, rid I a → booked b t → Cost.Ex E δ J (pair (pair (num 3) a) t)
      ((fun ω => (ω.T, { b with coins := (I, { ω with T := 0 }) :: b.coins })) <$> sample (coinLaw G)) (Cost.both (streams I.1) booked) g
      (432 * 2 ^ 48 + 2 ^ 17 * π) :=
  ⟨_, fun E β π _ δ _ Q R J b I a t ha ht => by
    have put (z : Held (coined I.1)) : Ev E (pair (pair (pair (num 3) a) t) z.w) (z.a.T, { b with coins := (I, { z.a with T := 0 }) :: b.coins })
        (Cost.both (streams I.1) booked) _ _ := ev_pair ((ev_snd z.ok).place 0 fun _ p => p.1) (ev_booked (ev_kept (ev_coins ht).inRound
      (ev_snd ha).inRound.inRound (ev_maybe (x := { z.a with T := 0 }) ((ev_snd z.ok).comp fun _ p => ev_snd'' p.2)) fun J => by
        by_cases e : J = I <;> simp [List.lookup_cons, beq_false_of_ne, e]) (ev_marks ht).inRound)
    exact ((((coins_made k).spec E β π δ Q R J I.1 _ ha.2.2).after (c' := .comp .fst (.comp .snd .fst)) rfl).mapThrough' put).mono (fun _ _ => id)
      (by omega), Sized.out.trans (by decide +kernel)⟩
abbrev passCode : Code := .comp (.pair .snd (.comp .snd .fst)) (.pair .id (.comp .ask .fst))
theorem answer_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 14) fun g => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] φ (x : Note G) (b : Book G) u t, ¬ x.isOra →
    (notePort β (bookPrices.at π φ)).call x (.inl u) → booked b t → Cost.Ex E δ (atop E (boxPort β φ)) (pair u t) (lowered (b.answer x))
      (Cost.both ((notePort β φ).reply x) booked) g ((notePort β (bookPrices.at π φ)).fee x) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.num 0, passCode, passCode, (fresh_made k).code, .pair (ap .get (.comp .fst .snd) (.comp .snd .fst)) .snd,
    .pair .id recoin_made.code, .pair .id (.pair (.comp .fst .snd) (ap .put (.comp .snd .snd) (.pair (.comp (placeCode 1) .fst)
      (.pair (.num 1) (.comp (placeCode 2) .fst))))), .pair (ap .get (.comp .snd .snd) (.comp .snd .fst)) .snd, .pair .id bump_made.code] 0,
    fun E β π L δ _ φ x b u t hx h ht => ?_, ?_⟩
  · have := L.large
    have pure {α} {r : Cost.Rep α} {y c n} (e : Ev E (pair u t) y r c n) := Ex.pure (δ := δ) (J := atop E (boxPort β φ)) (h := e)
    rcases x with x | I | I | ⟨I, e, w⟩ | ⟨no, y⟩ | no | ⟨no, y⟩
    · have X := (ex_passed (E := E) (δ := δ) (φ := φ) (t := t) h).mapThrough' (f := (·, b)) fun z => ev_pair (ev_snd z.ok) (ev_snd ht).inRound
      replace hx : ¬ x.isOra := hx
      obtain ⟨_, ⟨⟩, h, -⟩ := h
      rcases x with _ | _ | _
      · exact absurd rfl hx
      · subst h
        exact (Ex.pick (k := 1) rfl rfl X).mono (fun _ _ => id) (by simp only [notePort, boxPort, port, if_neg hx, Prices4.at, Price.at, sizes]; omega)
      · obtain ⟨_, _, rfl, -⟩ := h
        exact (Ex.pick (k := 2) rfl rfl X).mono (fun _ _ => id) (by simp only [notePort, boxPort, port, if_neg hx, Prices4.at, Price.at, sizes]; omega)
    · obtain ⟨a, ⟨⟩, h⟩ := h
      exact (Ex.pick (k := 3) rfl rfl ((fresh_made k).spec E β π δ _ _ _ b I a t h ht)).mono (fun _ _ => id)
        (by simp only [notePort, Prices4.at, Price.at, sizes]; omega)
    · obtain ⟨a, ⟨⟩, h⟩ := h
      exact (Ex.pick (k := 4) rfl rfl (pure (ev_pair (ev_byRid (ev_coins ht) (ev_snd h).inRound) (ev_snd ht)))).mono (fun _ _ => id)
        (by simp only [notePort, Prices4.at, Price.at, sizes]; omega)
    · obtain ⟨a, x, y, ⟨⟩, h, h', h''⟩ := h
      exact (Ex.pick (k := 5) rfl rfl (pure (ev_done (recoin_made.spec G E b I e w a x y t h h' h'' ht)))).mono (fun _ _ => id)
        (by simp only [notePort, Prices4.at, Price.at, show Nat.size 5 = 3 by decide +kernel]; omega)
    · obtain ⟨a, x, ⟨⟩, h, h'⟩ := h
      exact (Ex.pick (k := 6) rfl rfl (pure (ev_done (ev_booked (ev_coins ht) (ev_marked (ev_marks ht) (ev_part 1 h) (ev_maybe (ev_part 2 h'))))))).mono
        (fun _ _ => id) (by simp only [notePort, Prices4.at, Price.at, show Nat.size 6 = 3 by decide +kernel]; omega)
    · obtain ⟨a, ⟨⟩, h⟩ := h
      exact (Ex.pick (k := 7) rfl rfl (pure (ev_pair (table.get (ev_marks ht) (ev_snd h).inRound) (ev_snd ht)))).mono (fun _ _ => id)
        (by simp only [notePort, Prices4.at, Price.at, show Nat.size 7 = 3 by decide +kernel]; omega)
    · obtain ⟨a, x, ⟨⟩, h, h', h''⟩ := h
      exact (Ex.pick (k := 8) rfl rfl (pure (ev_done (bump_made.spec G E b no y a x t h h' h'' ht)))).mono (fun _ _ => id)
        (by simp only [notePort, Prices4.at, Price.at, sizes]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Books

open Books (booked ex_passed answer_made) in
theorem bookCert (k : Kit G) : BookCert k := by
  refine ⟨⟨.num 0, .comp .ask .fst, (answer_made k).code, .fst⟩, ?_, fun E β π L δ hG φ _ u _ => ⟨fun _ => booked, fun _ _ _ => ?_, ?_, ?_, ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact .ret ⟨trivial, 0, ⟨keyedBy.zero fun _ _ => rfl, fun _ => get_zero _⟩, by simp⟩
  · rintro (x | _ | _ | _ | _ | _ | _) v b t _ ho h _ <;> try cases ho
    replace ho : x.isOra := ho
    refine (ex_passed (E := E) (δ := 0) (φ := φ) (t := t) h).out.left (·, b) fun _ _ _ g => ⟨g.1, rfl, g.2.trans ?_⟩
    have := L.large
    simp only [notePort, boxPort, port, if_pos ho, Prices4.at, Price.at]; omega
  · intro x v b t _ ho h ht
    have := hG rfl
    exact ((answer_made k).spec E β π δ φ x b v t ho h ht).out.mono fun _ _ _ g => ⟨by cases x <;> exact g.1.1, 0, g.1.2, g.2.trans (by omega)⟩
  · exact fun _ _ _ _ _ h _ => .ret ⟨h, by simp only; omega⟩
end MoulinHelped.Adaptive.Code
