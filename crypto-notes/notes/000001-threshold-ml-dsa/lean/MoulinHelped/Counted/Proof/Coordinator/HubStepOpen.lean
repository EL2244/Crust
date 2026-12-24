import MoulinHelped.Counted.Proof.Coordinator.HubTask
import MoulinHelped.Counted.Proof.Programs.GameWStart
import MoulinHelped.Counted.Proof.Programs.WireTask
open Common Cost MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
open MoulinHelped.Counted.Programs.Safe (exLe exBind exMap exAs asked)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a m m' n j β π : ℕ} {b : Turn G}

theorem exMatrix {rho : Shared.Gauss.Key} (h : Ev E v rho (sized 258) c m) : Cost.Ex E δ (wiredPort (G := G) β φ) v (oraLow (call (Ora.a rho)))
    (sized (α := Mat) (2 ^ 18)) (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 1) c)))) (m + φ.ora + 300) :=
  exLe (Safe.asked (J := wiredPort β φ) (x := .ora (.a rho)) (s := 280) (f := φ.ora) ((evTag 0).two ((evTag 0).two ((evTag 1).two h))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, u, rfl, rfl, p⟩
    have : (code rho).size ≤ 258 := p.1 ▸ p.2
    obtain rfl := p.1
    exact ⟨⟨_, rfl, ⟨rfl, by change (pair (num 0) (pair (num 1) (code rho))).size ≤ _; simp only [Val.size, sizes, big]; omega⟩,
      by simp [Val.fst, ByteMove.isOra]⟩, by simp only [Val.size, sizes]; omega, le_rfl⟩)) (by simp only [sizes]; omega)
variable (k) in
theorem key_plans : Plans k (2 ^ 14) (fun _ _ => record) (keyLow (G := G)) (fun _ _ _ y w => dig y w ∧ y.length = 64)
    ⟨2 ^ 43, 0, 0, 0, 0, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply exLe
    · unfold keyLow; apply exBind (exMatrix (ev x.rho)); intro A
      apply exKeep (Ev.want (e := x.t) (r := vec 6)); intro T hT
      generalize x.t = T' at hT ⊢
      have : Has _ T' T := ⟨hT⟩
      apply exBind
      · have : Ev E (pair (pair w A.w) T) (Mat.app A.a fun n => (MoulinMajority.ofQ (nth T') n).2) (vec 6) _ _ :=
          Ev.want.comp (Wire.image_made.spec E (A.a, T'))
        have := Wire.evPacked this
        exact exHash Ev.wantCode (bitsBig E (by decide +kernel))
      intro y
      have := Wire.evPacked (E := E) (v := pair (pair (pair w A.w) T) y.w) (f := T') Ev.want
      have : Has dig y.a y.w := ⟨y.ok.1⟩
      exact exHash Ev.wantCode (bitsBig E (by decide +kernel))
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem size_cons (y : Bytes) (l : List Bytes) : (code (y :: l)).size = (code y).size + (code l).size + 1 := rfl
theorem size_short {y : Bytes} {n : ℕ} (e : y.length ≤ n) : (code y).size ≤ 8 * n + 2 := (sized_pack.2 ⟨rfl, by omega⟩ : sized _ y _).2
theorem parts_eq (b : Turn G) (y : Bytes) : b.parts y = text "moulin-h-1" :: le 1 (if b.size.slots = 0 then 2 else 4) :: le 1 b.K ::
    b.c.a.committee :: counted (b.S.map G.point) :: b.c.a.name :: counted (b.T.sort (· ≤ ·)) ::
    if b.size.slots = 0 then [y] else [le 1 b.size.slots ++ le 1 b.size.holderCount, y] := by
  unfold Turn.parts; split_ifs <;> rfl
theorem turn.points (h : turn β j b w) : (b.T.sort (· ≤ ·)).length ≤ 128 := by
  rw [length_sort]; exact (card_le_card h.2.1.2.2.2).trans (card_image_le.trans ((List.toFinset_card_le _).trans h.2.2.2.2.1.1.1))
theorem parts_size (h : turn β j b w) {y : Bytes} (e : y.length = 64) :
    (code (b.parts y)).size ≤ (code b.c.a.committee).size + (code b.c.a.name).size + 2 ^ 12 := by
  have := size_short (Named.out (s := "moulin-h-1")); have := size_short (Byte.le_length 1 (if b.size.slots = 0 then 2 else 4)).le
  have := size_short (Byte.le_length 1 b.K).le; have := size_short e.le
  have := size_short (y := le 1 b.size.slots ++ le 1 b.size.holderCount) (n := 2) (by simp [Byte.le_length])
  have := size_short (y := counted (b.S.map G.point)) (n := 129) (by
    have : b.S.length ≤ 128 := h.2.2.2.1.1.1.1.1
    simp [counted, List.length_flatMap, Byte.le_length, Function.comp_def] at this ⊢; omega)
  have := size_short (y := counted (b.T.sort (· ≤ ·))) (n := 129) (by
    have := h.points
    simp [counted, List.length_flatMap, Byte.le_length, Function.comp_def] at this ⊢; omega)
  rw [parts_eq]; split_ifs with g <;> simp only [g, if_true, if_false] at * <;>
    simp only [size_cons, show (code ([] : List Bytes)).size = 1 from rfl] <;> omega
def coded : Cost.Rep (List Bytes) := fun l w => w = code l
theorem codeNil : Ev E v [] coded (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem codeCons {y : Bytes} {l : List Bytes} (h : Ev E v y (sized a) c m) (h' : Ev E v l coded c' m') :
    Ev E v (y :: l) coded (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, q⟩ => by rw [e, p.1, show _ = _ from q]; rfl
variable (k)
theorem counted_builds : Builds k (2 ^ 10) (fun _ _ => many cnt 128) (fun l : List (Party G) => counted (l.map G.point))
    (fun _ _ _ => sized (2 ^ 11)) ⟨2 ^ 21, 0, 0, 256, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L j x w h => ?_, ?_⟩
  · have S := ev_id (E := E) h
    have Q : ∀ z : Cost.Held cnt, Ev E (pair w z.w) (G.point z.a) (upto 128) _ _ := fun z => evPoint (h := ev_snd z.ok)
    have P : Ev E w (x.map G.point) (many (upto 128) 128) _ _ := inferInstance
    replace P : Ev E w (x.map G.point) (many (sized 9) 128) _ _ := P.as fun _ g => many_mono (fun _ _ => Sub.out _ _) g g.1
    clear S Q
    exact (Ev.within (Ev.wantCode (e := counted (x.map G.point))) (bits₀ E (by decide +kernel))).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem points_builds : Builds k (2 ^ 10) turn (fun b : Turn G => counted (b.T.sort (· ≤ ·))) (fun _ _ _ => sized (2 ^ 11)) ⟨2 ^ 21, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L j x w h => ?_, ?_⟩
  · have P : Ev E w (x.T.sort (· ≤ ·)) (many (sized 9) 128) _ _ := (have := ev_id (E := E) h; (inferInstance : Ev E w x.T (keptBy _ _) _ _)).as fun _ g =>
      g.1 ▸ (many_code fun y e => ⟨rfl, size_le_of_lt (d := 8) (by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (g.2.2 ((mem_sort _).1 e)); exact (Programs.point_le i).trans_lt (by decide))⟩).le h.points
    exact (Ev.within (Ev.wantCode (e := counted (x.T.sort (· ≤ ·)))) (bits₀ E (by decide +kernel))).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem parts_builds : Builds k (2 ^ 13) (fun β j (x : Turn G × Bytes) w => Cost.both (turn β j) dig x w ∧ x.2.length = 64)
    (fun x => x.1.parts x.2) (fun β _ _ l w => strings (β - 2 ^ 29) 9 l w) ⟨2 ^ 23, 0, 0, 256, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L j x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have K := evK (E := E) (v := w) (ev x.1)
    have C := (counted_builds k).call (E := E) (v := w) (j := j) x.1.S (ev x.1.S (r := seatsOn _ _)) fun _ u => u.1
    have D := (points_builds k).call (E := E) (v := w) (j := j) x.1 (ev x.1)
    have B : Ev E w x.1.c (life β j) _ _ := ev x.1.c
    have Y := codeCons (E := E) (v := w) (ev x.2) codeNil
    refine Ev.le (Ev.as ((parts_eq ..).symm ▸ codeCons (y := text "moulin-h-1") Ev.wantCode (codeCons (y := le 1 (if x.1.size.slots = 0 then 2 else 4)) Ev.wantCode
      (codeCons (y := le 1 x.1.K) Ev.wantCode (codeCons (ev x.1.c.a.committee) (codeCons C (codeCons (ev x.1.c.a.name) (codeCons D
      (Safe.evIte (P := x.1.size.slots = 0) Ev.wantCode (fun _ => Y) fun _ => codeCons (y := le 1 x.1.size.slots ++ le 1 x.1.size.holderCount) Ev.wantCode Y))))))))
      fun u (g : coded (x.1.parts x.2) u) => ?_)
      (paid₀ E (by decide +kernel))
    have := parts_size h.1.1 h.2; have : (code x.1.c.a.committee).size + (code x.1.c.a.name).size + 2 ^ 30 ≤ β := h.1.1.1.2.2
    exact ⟨⟨g, by rw [show u = _ from g]; omega⟩, by dsimp only; rw [parts_eq]; split_ifs <;> simp⟩
  · exact Sized.out.trans (by decide +kernel)
theorem opens_plans : Plans k (2 ^ 15) turn (Turn.opens (G := G)) (fun β j _ => entry β j) ⟨2 ^ 43 + 2 ^ 35 + 2 ^ 24, 2 ^ 10 + 2 ^ 8 + 2 ^ 4, 0, 256, 0, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j b w h => ?_, ?_⟩
  · have : Has _ b w := ⟨h⟩
    have e := h.wide; have := L.large.2.2
    apply exLe
    · unfold Turn.opens; apply exMap ((key_plans k).call (j := j) _ (ev b.c.a.key)); intro y
      apply Ev.keep ((parts_builds k).call (j := j) (b, y.a) (ev_pair (ev b) (ev_snd y.ok.1)) fun _ g => ⟨g, y.ok.2⟩); intro u p
      have A : Ev E (pair (pair w y.w) u) (encode (b.parts y.a)) (short β) _ _ := (ev_snd p).comp fun u g =>
        (encode_made.spec E β 9 β _ u ⟨sized_le (by omega) g.1, g.2⟩ ((encode_bits g).trans (by
          have := Nat.size_le.2 (show β - 2 ^ 29 < 2 ^ 257 by omega); rw [wd_eq]; omega))).as fun _ q => ⟨q.1, by
            have := encode_bits g; have := Nat.size_le.2 (show β - 2 ^ 29 < 2 ^ 257 by omega); rw [wd_eq] at *
            exact (sized_pack.2 ⟨q.1, by omega⟩ : sized _ _ _).2⟩
      have T : Ev E (pair (pair w y.w) u) b.task task _ _ := Ev.comp (ev b) (batch_made.spec G E β j b)
      have I : Ev E (pair (pair w y.w) u) b.i seat _ _ := Ev.party (ev b.i)
      have P : Ev E (pair (pair w y.w) u) (b.parts y.a) (strings β 9) .snd 1 := ev_snd ⟨sized_le (by omega) p.1, p.2⟩
      have Z : Ev E (pair (pair w y.w) u) (Sum.inl 0) Wire.spot _ _ := Wire.evInl (c := .num 0) (m := 1) ⟨_, _, rfl, cnt_of (by decide), le_rfl⟩
      have O : Ev E (pair (pair w y.w) u) (∅ : Finset ℕ) Programs.picked (.num 0) 1 := ⟨_, _, rfl, ⟨by simp [code], by simp⟩, le_rfl⟩
      have N : Ev E (pair (pair w y.w) u) (b.link y.a) (Wire.wl β) _ _ := Wire.mkLink ⟨.inl h.seat, fun _ => ⟨rfl, rfl⟩, fun g => nomatch g⟩
      have F : Ev E (pair (pair w y.w) u) (b.task.plan.party b.task b.i) (going β (earlyKind G) ⟨b.task, []⟩ b.i 3) _ _ :=
        going.start (K := earlyKind G) (d := ⟨b.task, []⟩) 30 (evEnd.as fun _ _ => rfl) (member_within L.ok.1 h.ok b.i) (by decide) (by simp)
          (by decide) (closes_all (fun _ => trivial) (fun _ => (by decide : 30 ≤ 31)) _) (asks_none _ _)
      have V : Ev E (pair (pair w y.w) u) ({} : ByteBlame.View G) (seen b.task) (.pair (.num 1) (.num 0)) 4 :=
        ⟨_, _, rfl, ⟨⟨⟨rfl, by decide⟩, fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩, fun _ _ => rfl⟩, le_rfl⟩
      have C : Ev E (pair (pair w y.w) u) (0 : At G) spots (.num 0) 1 := ⟨_, _, rfl, fun _ => (get_zero _).symm ▸ cnt_of (n := 0) (by decide), le_rfl⟩
      exact (ev_pair (ev b) (ev_pair A (ev_pair F (ev_pair N (ev_pair (evNil (r := any) (k := 0)) (ev_pair V
        (ev_pair (ev_common0 (by omega)) C))))))).tag 1 fun _ ⟨q₀, q₁, q₂, q₃, q₄, q₅⟩ => ⟨rfl, ⟨q₀, q₁, ⟨⟨[], q₂⟩, member_within L.ok.1 h.ok b.i⟩,
          ⟨⟨⟨q₃, ⟨_, _, _, rfl⟩, by omega⟩, rfl⟩, rfl, h.seat⟩, ⟨many_nil.2 (many_nil.1 q₄), by simp [First]⟩, q₅⟩, rfl, Nat.zero_le _, rfl, fun _ => ⟨_, _, rfl⟩⟩
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
