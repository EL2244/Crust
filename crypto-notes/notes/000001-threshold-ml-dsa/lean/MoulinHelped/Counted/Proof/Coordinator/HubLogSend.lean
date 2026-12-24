import MoulinHelped.Counted.Proof.Coordinator.HubLogMove
open Cost MoulinHelped.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.OnBytes (Log)
open MoulinHelped.Counted.Programs.Safe (exLe exBind exMap evIte exAs exPure)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}

theorem evSpot {f : At G} {x : Party G} (h : Ev E v f spots c m) (h' : Ev E v x seat c' m') :
    Ev E v (f x) cnt (.comp .snd (ap .get c c')) (m + m' + 518) :=
  ((evGet h h').comp (c' := .snd) (m' := 1) fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le (by omega)
theorem evOwn {x : ByteBlame.View G} {y : Party G} (h : Ev E v x view c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x.own y) (sized (2 ^ 28)) (onSome (ap .get (.comp .snd c) c') (.num 1) .snd) (m + m' + 2 * b + 17) :=
  (evOr (evGet (f := x.own) (h.comp (c' := .snd) (m' := 1) fun _ p => ⟨_, _, rfl, p.2, le_rfl⟩) h') (evNoBytes (by decide))).le (by omega)
theorem evCommon {x : ByteBlame.View G} (h : Ev E v x view c m) : Ev E v x.common (sized (2 ^ 28)) (.comp .fst c) (m + 2) :=
  h.comp fun _ p => ⟨_, 1, rfl, p.1, le_rfl⟩
theorem evCoded [Data X] [Data Y] {x : X} {y : Y} (t : ℕ) (h : Ev E v x (sized a) c m) (e : code y = code (t, x)) (g : a + 8 ≤ b) (l : t < 2 ^ 4 := by decide) :
    Ev E v y (sized b) (.pair (.num t) c) (m + 6) :=
  (h.tag t fun u p => ⟨by rw [e, p.1]; rfl, by have := p.2; have := Nat.size_le.2 l; simp only [Val.size]; omega⟩).le
    (by have := Nat.size_le.2 l; omega)
theorem move_made (G : Setup) : Made 400 fun g => ∀ E β (x : Hand G) y wx wy, 2 ^ 30 ≤ β → hand β x wx → seat y wy →
    Ev E (pair wx wy) (x.move y) (sized β) g (2 ^ 11) := by
  apply Exists.intro (Cost.pick (.comp .fst .fst) [_, _, _, _] 0); refine ⟨fun E β x y wx wy e hx hy => ?_, ?_⟩
  · have J := ev_snd (E := E) (v := wx) hy
    have run : run E (.comp .fst .fst) (pair wx wy) = pure (wx.fst, 3) := rfl
    have A (x : At G) (h : spots x wx.snd.fst) : Ev E (pair wx wy) (x y) cnt _ _ :=
      evSpot (⟨_, 5, rfl, h, le_rfl⟩ : Ev E _ _ _ (.comp .fst (.comp .snd .fst)) 5) J
    · cases x with
      | start d =>
        exact (Ev.pick (hx.1 ▸ run) rfl ((evCoded (b := β) (y := Hand.move _ y) 4 (codePair (h := J) (h' := (⟨_, 3, rfl, hx.2, le_rfl⟩ : Ev E _ d _ (.comp .snd .fst) 3))) rfl
          (by omega)).le (n := 1900) (by omega))).le (by decide)
      | reply c v =>
        have V : Ev E (pair wx wy) v view (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, hx.2.2, le_rfl⟩
        exact (Ev.pick (hx.1 ▸ run) rfl ((evCoded (b := β) (y := Hand.move _ y) 5 (codePair (h := A c hx.2.1) (h' := codePair (h := evCommon V) (h' := evOwn V J))) rfl
          (by omega)).le (n := 1900) (by omega))).le (by decide)
      | stop c =>
        exact (Ev.pick (hx.1 ▸ run) rfl ((evCoded (b := β) (y := Hand.move _ y) 6 (evSpot (⟨_, 3, rfl, hx.2, le_rfl⟩ : Ev E _ c _ (.comp .snd .fst) 3) J) rfl
          (by omega)).le (n := 1900) (by omega))).le (by decide)
      | wave c d =>
        exact (Ev.pick (hx.1 ▸ run) rfl ((evCoded (b := β) (y := Hand.move _ y) 7 (codePair (h := A c hx.2.1)
          (h' := (⟨_, 5, rfl, hx.2.2, le_rfl⟩ : Ev E _ d _ (.comp .snd (.comp .snd .fst)) 5))) rfl (by omega)).le (n := 1900) (by omega))).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem ask_eq (x : Hand G) (y : Party G) (s : Log G) :
    (x.ask y).serve (logged k) s = (fun r => (said _ r.1, r.2)) <$> logged k (x.move y) s := by cases x <;> rfl
theorem move_moves (x : Hand G) (y : Party G) : ¬ (x.move y).isOra := by cases x <;> simp [Hand.move, ByteMove.isOra]
theorem links_made (G : Setup) : Made 200 fun g => ∀ E n (x : ByteBlame.CoordRuns G) a b wx wa wb, n < 2 ^ 299 → mine n x wx → upto n a wa →
    upto (n + 1) b wb → a ≤ b → b ≤ a + 1 → Ev E (pair wx (pair wa wb)) (x.1 ++ List.Ico a b, x.2) (mine (n + 1)) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E n x a b wx wa wb e hx ha hb l l' => ?_, ?_⟩
  · have A : Ev E (pair wx (pair wa wb)) a cnt (.comp .fst .snd) 3 := ⟨_, _, rfl, uptoCnt (by omega) ha, le_rfl⟩
    have B : Ev E (pair wx (pair wa wb)) b cnt (.comp .snd .snd) 3 := ⟨_, _, rfl, uptoCnt (by omega) hb, le_rfl⟩
    have X₁ : Ev E (pair wx (pair wa wb)) x.1.reverse (many cnt n) (.comp .fst .fst) 3 := ⟨_, _, rfl, hx.1, le_rfl⟩
    have X₂ : Ev E (pair wx (pair wa wb)) x.1 asSet (.comp (placeCode 1) .fst) 5 := ⟨_, _, rfl, hx.2.1, le_rfl⟩
    have X₃ : Ev E (pair wx (pair wa wb)) x.2 asSet (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, hx.2.2, le_rfl⟩
    refine' ((inferInstance : Ev E _ (a < b) (sized 2) _ _).branch (fun _ => test_zero) (fun g => ((A.two X₁).two
      ((X₂.insert (s' := x.1 ++ [a]) A (by simp [or_comm])).two X₃)).as ?a) fun g => (⟨_, 1, rfl, ?b, le_rfl⟩ : Ev E _ _ _ .fst 1)).le (by decide)
    case a =>
      rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, p'⟩, _, _, rfl, q, q'⟩
      obtain rfl : b = a + 1 := by omega
      rw [List.Ico.succ_singleton]
      exact ⟨by rw [List.reverse_append]; exact many.cons p p', q, q'⟩
    case b => rw [List.Ico.eq_nil_of_le (by omega), List.append_nil]; exact hx.mono (by omega)
  · exact Sized.out.trans (by decide +kernel)
variable (k) in
def turned (t : Task G) (n : ℕ) : Cost.Rep (Round G) := Cost.both (heardAt t) (Cost.both (mine n) (log k n))
theorem hand_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] δ φ n t (x : Hand G) (z : Round G) y wx wz wy, n < 2 ^ 299 →
    2 ^ 30 ≤ β → hand β x wx → turned k t n z wz → seat y wy → y ∈ t.partyList →
    Ex E δ (downPort G β φ) (pair wx (pair wz wy)) (handLow k x z y) (turned k t (n + 1)) g (2 ^ 14 + 8 * π + φ.move) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ n t x z y wx wz wy e e' hx hz hy m => ?_, ?_⟩
  · have S : Ev E (pair wx (pair wz wy)) z.2.2 (log k n) (.comp .snd (.comp .snd (.comp .fst .snd))) 7 := ⟨_, _, rfl, hz.2.2, le_rfl⟩
    have J : Ev E (pair wx (pair wz wy)) y seat (.comp .snd .snd) 3 := ⟨_, _, rfl, hy, le_rfl⟩
    have M := use2 (⟨_, 1, rfl, hx, le_rfl⟩ : Ev E (pair wx (pair wz wy)) x _ .fst 1) J fun u w => (move_made G).spec E β x y u w e'
    rw [handLow, ask_eq, Functor.map_map]
    refine' exLe (exMap (exUse2 S M fun u w p q => q.1 ▸ (logged_made k).spec E β π δ φ n _ _ u e p (move_moves x y) (q.1 ▸ q.2)) fun r => ?a) ?b
    case a =>
      have N := (evLen S).inRound (s := r.w)
      have R₁ : Ev E (pair (pair wx (pair wz wy)) r.w) (said _ r.a.1) (sized (2 ^ 38)) (.comp .fst .snd) 3 :=
        ⟨_, _, rfl, said_reply (move_moves x y) r.ok.1.1, le_rfl⟩
      have R₂ : Ev E (pair (pair wx (pair wz wy)) r.w) r.a.2 (log k (n + 1)) (.comp .snd .snd) 3 := ⟨_, _, rfl, r.ok.1.2, le_rfl⟩
      have H : Ev E (pair (pair wx (pair wz wy)) r.w) z.1 (table (Cost.both (sized (2 ^ 38)) cnt)) (.comp .fst (.comp .fst (.comp .snd .fst))) 7 :=
        ⟨_, _, rfl, hz.1.1, le_rfl⟩
      have X : Ev E (pair (pair wx (pair wz wy)) r.w) z.2.1 (mine n) (.comp (placeCode 1) (.comp .fst (.comp .snd .fst))) 9 :=
        ⟨_, _, rfl, hz.2.1, le_rfl⟩
      exact ((table.put (f' := update z.1 y (said _ r.a.1, z.2.2.parties.length)) H J.inRound
        (ev_pair R₁ (N.as fun _ => uptoCnt (by omega))) (update_self ..) fun _ g => update_of_ne g ..).two
        ((use2 X (N.two (evLen R₂)) fun u _ p ⟨_, _, g, q, q'⟩ => g ▸ (links_made G).spec E n _ _ _ u _ _ e p q q' r.ok.2.1 r.ok.2.2).two R₂)).as
        fun _ ⟨_, _, g, p, _, _, g', q, q'⟩ => g ▸ g' ▸ ⟨⟨p, fun i hi => by
          exact (congrArg Prod.fst (update_of_ne (fun e : i = y => hi (e ▸ m)) ..)).trans (hz.1.2 i hi)⟩, q, q'⟩
    case b => omega
  · exact Sized.out.trans (by decide +kernel)
theorem send_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] δ φ n t (x : Hand G) (y : ByteBlame.CoordRuns G) s wt wx wy,
    n + 128 < 2 ^ 299 → 2 ^ 30 ≤ β → many seat 128 t.partyList wt → hand β x wx → Cost.both (mine n) (log k n) (y, s) wy →
    Ex E δ (downPort G β φ) (pair wt (pair wx wy)) (sendLow k t x y s) (turned k t (n + 128)) g (2 ^ 22 + 2 ^ 11 * π + 128 * φ.move) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ n t x y s wt wx wy e e' ht hx hy => ?_, ?_⟩
  · have T : Ev E (pair wt (pair wx wy)) t.partyList (many seat 128) .fst 1 := ⟨_, _, rfl, ht, le_rfl⟩
    have A : Ev E (pair wt (pair wx wy)) (honest t) (many seat 128) _ _ := Ev.want (e := t.partyList.filter fun i => decide (i ∉ G.corrupt))
    have l := A.long
    refine' exLe ((Ex.fold (fun i => turned k t (n + ((honest t).length - i))) (A.as fun _ => many_mem)
      (⟨_, 5, rfl, ?a, le_rfl⟩ : Ev E _ _ _ (.pair (.num 0) (.comp .snd .snd)) 5) fun i hi z j => ?b).mono (fun _ _ p => ?c) le_rfl) ?d
    case a => rw [Nat.sub_self]; exact ⟨⟨fun _ => (get_zero _).symm ▸ ⟨⟨rfl, by decide⟩, rfl, by decide⟩, fun _ _ => rfl⟩, hy⟩
    case b =>
      rw [show n + ((honest t).length - i) = n + ((honest t).length - (i + 1)) + 1 by omega]
      exact ((hand_made k).spec E β π δ φ _ t x z.a j.a wx z.w j.w (by omega) e' hx z.ok j.ok.1 (List.mem_of_mem_filter j.ok.2)).after
        (c' := .pair (.comp (placeCode 1) (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd)) rfl
    case c => exact ⟨p.1, p.2.1.mono (by omega), p.2.2.mono (by omega)⟩
    case d => simp only [sizes]; ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evPart {x : X} {r : Cost.Rep X} {u : Val} (i : ℕ) (h : r x (place i u)) (e : Ev E v () (same u) c m) :
    Ev E v x r (.comp (placeCode i) c) (m + (2 * i + 1) + 1) := e.place i fun _ g => (show _ = u from g) ▸ h
theorem go_made (k : Kit G) : Made (2 ^ 13 + 2 ^ 12 + 2 ^ 8) fun g => ∀ E β π [Lends E G k β π] δ φ j n (x : Next G) (y : ByteBlame.CoordRuns G) s wx wy,
    n + 128 < 2 ^ 299 → 2 ^ 30 ≤ β → next β j x wx → Cost.both (mine n) (log k n) (y, s) wy →
    Ex E δ (downPort G β φ) (pair wx wy) (x.go k y s) (Cost.both (stage β j) (Cost.both (mine (n + 128)) (log k (n + 128)))) g
      (2 ^ 24 + (2 ^ 11 + 2 ^ 8) * π + 128 * φ.move) := by
  apply Exists.intro (Cost.pick (.comp .fst .fst) [.pair (.comp .snd .fst) .snd, _] 0)
  refine ⟨fun E β π L δ φ j n x y s wx wy e e' hx hy => ?_, ?_⟩
  · have run : run E (.comp .fst .fst) (pair wx wy) = pure (wx.fst, 3) := rfl
    cases x with
    | stop o =>
      have A : Ev E (pair wx wy) (o, y, s) (Cost.both (stage β j) (Cost.both (mine (n + 128)) (log k (n + 128)))) (.pair (.comp .snd .fst) .snd) 5 :=
        ⟨_, _, rfl, ⟨hx.2, hy.1.mono (by omega), hy.2.mono (by omega)⟩, le_rfl⟩
      exact exLe (Ex.pick (hx.1 ▸ run) rfl (exPure A)) (by simp only [sizes]; omega)
    | gather b l u opens x o =>
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
      have W : Ev E (pair wx wy) () (same wx) .fst 1 := evFst rfl
      have O : Ev E (pair wx wy) o (after β b l) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) .fst) 13 :=
        ⟨_, _, rfl, h₆, le_rfl⟩
      have T := use2 (evPart 2 (u := wx) h₂ W) O ((crowd_made k).spec E β π b _ l o)
      refine' exLe (Ex.pick (h₀ ▸ run) rfl (exMap (exUse2 T ((evPart 5 (u := wx) h₅ W).two (ev_snd hy)) fun _ _ p ⟨_, _, g, q, q'⟩ =>
        g ▸ (send_made k).spec E β π δ φ n _ x y s _ _ _ e e' p q q') fun r => ?a)) ?b
      case a =>
        have W := W.inRound (s := r.w)
        have R₁ : Ev E (pair (pair wx wy) r.w) r.a.1 (heardAt (o.task b)) (.comp .fst .snd) 3 := ⟨_, _, rfl, h₂.1.2 ▸ r.ok.1.crowd, le_rfl⟩
        have R₂ : Ev E (pair (pair wx wy) r.w) r.a.2 _ (.comp .snd .snd) 3 := ⟨_, _, rfl, r.ok.2, le_rfl⟩
        have O : Ev E (pair (pair wx wy) r.w) o (after β b l) (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))
          (.comp .fst .fst)) 15 := ⟨_, _, rfl, h₆, le_rfl⟩
        exact ev_pair ((ev_pair (evPart 1 (u := wx) h₁ W) (ev_pair (evPart 2 (u := wx) h₂ W) (ev_pair (evPart 3 (u := wx) h₃ W)
          (ev_pair (evPart 4 (u := wx) h₄ W) (ev_pair R₁ O))))).tag (y := Stage.gathered b l u opens r.a.1 o) 2 fun _ p => ⟨rfl, p⟩) R₂
      case b => simp only [sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
