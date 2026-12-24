-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgClaims`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgAll
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

abbrev two : _root_.Cost.Rep (Fp × Fp) := _root_.Cost.both fp fp
abbrev bare : _root_.Cost.Rep (((ℕ → ℕ → Fp × Fp) × ℕ) × ℕ × Tape) :=
  _root_.Cost.both known (_root_.Cost.both (upto 64) (_root_.Cost.both (table (sized 21)) (many claim (2 ^ 19))))
theorem wd64 : wd 64 = 8 := by decide +kernel
theorem go_claims (R H) (mask : Option Bool) (p : Pairs Fp) (x : ℕ → Fp) (t) (s : Tape) : go R H (openRelations mask n p x) t s =
    if t < H then some (some (fun i => if i < n then R t (s.1 t + i) else 0, t + 1), (update s.1 t (s.1 t + n), s.2))
    else some (none, s.1, ((List.range n).map fun i => (⟨p.map fun y => (y.1 i, y.2 i), x i, mask⟩ : Relation Fp)).reverse ++ s.2) := by
  simp only [openRelations, go, List.length_map, List.length_range]
  split_ifs
  · show some (some (_, _), _) = _
    congr 4; funext i
    split_ifs with e
    · rw [List.getD_eq_getElem _ _ (by simpa using e)]; simp
    · exact List.getD_eq_default _ _ (by simpa using e)
  · rfl
theorem heard_made : Made 200 fun c => ∀ (E : Library) (M : ℕ) (z : Held (_root_.Cost.both bare (upto M))), M ≤ 2 ^ 19 →
    Ev E z.w (fun i => if i < z.a.2 then z.a.1.1.1 z.a.1.2.1 (z.a.1.2.2.1 z.a.1.2.1 + i) else 0, z.a.1.2.1 + 1,
      update z.a.1.2.2.1 z.a.1.2.1 (z.a.1.2.2.1 z.a.1.2.1 + z.a.2)) (_root_.Cost.both (capped M two) (_root_.Cost.both (upto (64 + 1)) (table (sized 22)))) c
      (M * 400 + 400) := by
  apply Exists.intro; refine ⟨fun E M z e => ?_, ?_⟩
  · have hs : M.size ≤ 20 := Nat.size_le.2 (by omega)
    have := wd_eq M; have := wd64; have : wd 1 = 2 := by decide +kernel
    have h1 : Ev E z.w (fun i => if i < z.a.2 then z.a.1.1.1 z.a.1.2.1 (z.a.1.2.2.1 z.a.1.2.1 + i) else 0) (capped M two) _ _ :=
      ev_capped (n := z.a.2) (m := 280) Ev.want (fun i l => by
        simp only [if_pos l]; exact Ev.le Ev.want (by omega)) fun i l => if_neg (by omega)
    have h2 : Ev E z.w (z.a.1.2.1 + 1) (upto (64 + 1)) _ _ := Ev.want
    have h3 : Ev E z.w (update z.a.1.2.2.1 z.a.1.2.1 (z.a.1.2.2.1 z.a.1.2.1 + z.a.2)) (table (sized 22)) _ _ :=
      Ev.as (r := table (sized (max 21 (max 21 (wd M) + 1)))) Ev.want fun _ u i => sized_le (by omega) (u i)
    refine Ev.le inferInstance ?_
    have := Nat.mul_le_mul_left M (show 280 + 4 * M.size + 28 ≤ 400 by omega)
    omega
  · exact Sized.out.trans (by decide +kernel)
abbrev claimsCode (c' c : Code) : Code := .comp (.ite (ap .sub (.comp .snd (.comp .fst sf)) (.comp .fst (.comp .snd sf)))
  (.comp (.pair (.num 1) (.pair (.pair (.num 1) (.pair fs (.comp .fst ss)))
    (.pair (.comp .snd ss) (.comp .snd (.comp .snd (.comp .snd .fst)))))) (.pair sf (.comp heard_made.code (.pair sf .snd))))
  (.pair (.num 1) (.pair (.num 0) (.pair (.comp .fst (.comp .snd (.comp .snd sf)))
    (upToBy .snd (.comp .snd (.comp .snd (.comp .snd sf))) (.pair (.comp c (.pair (.comp .fst (.comp .fst ff)) sf)) .snd))))))
  (.pair .id (.comp c' .fst))
theorem Lifted.claims {mask : Option Bool} {p : Pairs Fp} {x : ℕ → Fp} (hM : M ≤ 2 ^ 19) (hn : Ev E v n (upto M) c' m')
    (h : ∀ i : Held (upto M), i.a < n → Ev E (pair v i.w) (⟨p.map fun y => (y.1 i.a, y.2 i.a), x i.a, mask⟩ : Relation Fp) claim c m) :
    Lifted E v (openRelations mask n p x) (capped M two) (claimsCode c' c) (M * (m + 500) + m' + 600) M := ⟨fun N g z => by
  have hs : M.size ≤ 20 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul_left M (show 400 ≤ m + 500 by omega)
  have := Nat.mul_le_mul_left M (show m + 20 + 2 * M.size + 17 ≤ m + 500 by omega)
  have hn' := hn.most
  obtain ⟨⟨⟨R, H⟩, t, s⟩, w, ⟨hR, hH⟩, ht, hs₁, hs₂, hs₃⟩ := z
  dsimp only at hR hH ht hs₁ hs₂ hs₃
  simp only [go_claims]
  refine Ev.le (Ev.keep (m' := M * (m + 500) + 500) hn.inRound fun u e => ?_) (by omega)
  refine Ev.le (Ev.branch (p := t < H) (t := ()) (rt := fun _ x => x = num (H - t)) (m := 40) (m' := M * 400 + 450)
    (m'' := M * (m + 20 + 2 * M.size + 17) + 50) ?_ (fun _ q => by simp [q]; omega) (fun l => ?_) fun l => ?_) (by omega)
  · have := Nat.size_le_size (show H ≤ 64 from hH.2); have := Nat.size_le_size (show t ≤ 64 from ht.2); have := wd_eq 64; have := wd64
    refine ⟨_, 7 + 7 + 1 + (H.size + t.size + 1) + 1, ?_, rfl, by omega⟩
    show _ = pure (num (nat (num H) - nat (num t)), _ + ((nat (num H)).size + (nat (num t)).size + 1) + 1)
    rw [← hH.1, ← ht.1]; rfl
  · rw [if_pos l]
    obtain ⟨y, j, h1, ⟨h2, h3, h4⟩, h5⟩ := (heard_made.spec E M ⟨(((R, H), t, s), n), pair w u, ⟨⟨hR, hH⟩, ht, hs₁⟩, e⟩ hM).out
    refine ⟨pair (num 1) (pair (pair (num 1) (pair y.fst y.snd.fst)) (pair y.snd.snd w.snd.snd.snd)),
      3 + (5 + j + 1) + 1 + 29 + 1, ?_, ⟨rfl, ⟨rfl, h2, h3.1, show t + 1 ≤ 64 from l.trans_le hH.2⟩,
      ⟨fun i => ⟨(h4 i).1, ?_⟩, hs₁.2⟩, fun i => ?_, hs₃.trans (by omega)⟩, by omega⟩
    · simp only [run]; show (((run E heard_made.code (pair w u)).bind _).bind _).bind _ = _; rw [h1]; rfl
    · have : update s.1 t (s.1 t + n) i ≤ 2 ^ 19 := by
        have := hs₂ i; have := hs₂ t; rw [update_apply]; split_ifs <;> omega
      show (y.snd.snd.get _).size ≤ 21
      rw [(h4 i).1]; exact Nat.succ_le_succ (Nat.size_le.2 (by dsimp only; omega))
    · have := hs₂ i; have := hs₂ t; show update s.1 t (s.1 t + n) i ≤ _; rw [update_apply]; split_ifs <;> omega
  · rw [if_neg l]
    have h1 := ev_loop (E := E) (v := pair (pair v w) u) (m := m + 20) (m' := 9) (j := 1) (n := n) (N := M) (d := .snd)
      (c' := .comp .snd (.comp .snd (.comp .snd sf))) (c := .pair (.comp c (.pair (.comp .fst (.comp .fst ff)) sf)) .snd)
      (f := fun k => ((List.range k).map fun i => (⟨p.map fun y => (y.1 i, y.2 i), x i, mask⟩ : Relation Fp)).reverse ++ s.2)
      (many claim (2 ^ 19)) (ev_snd e) ⟨_, _, rfl, hs₁.2, le_rfl⟩ fun i l y q =>
        (((Ev.shift (m := 11) rfl (h i l)).two (ev_snd q)).as fun _ ⟨_, _, e, a, b⟩ => by
          rw [e, List.range_succ, List.map_append, List.reverse_append]
          exact (many.cons a b).le (by simp; omega)).le (by omega)
    obtain ⟨y, j, h1, h2, h3⟩ := h1.out
    refine ⟨pair (num 1) (pair (num 0) (pair w.snd.snd.fst y)), 2 + (1 + (9 + j + 1) + 1) + 1, ?_,
      ⟨rfl, rfl, ⟨hs₁.1, h2⟩, fun i => (hs₂ i).trans (by omega), by simp; omega⟩, by omega⟩
    revert h1; generalize upToBy _ _ _ = g; intro h1
    simp only [run]; show (((run E g _).bind _).bind _).bind _ = _; rw [h1]; rfl⟩
theorem ev_fixed (M : ℕ) : Ev E v M (upto M) (.num M) (M.size + 1) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
theorem ev_side (b : Code) (g : Fp × Fp → Fp) (hg : g 0 = 0) (hb : ∀ z : Held two, Ev E z.w (g z.a) fp b 1) (hM : M ≤ 2 ^ 19)
    (z : Held (capped M two)) : Ev E (pair v z.w) (fun i => g (z.a i)) (capped M fp) (fill (.num M) (.comp b (ap .get sf .snd)))
      (M * 200 + 40) := by
  have hs : M.size ≤ 20 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul_left M (show 60 + 4 * M.size + 28 ≤ 200 by omega)
  refine Ev.le (ev_capped (m := 60) (ev_fixed M) (fun i l => ?_) fun i l => by rw [z.ok.2 i l, hg]) (by omega)
  have := wd_eq M
  exact Ev.le (Ev.comp (Ev.op (k := 42) .get (⟨z.w, 3, rfl, z.ok.1, le_rfl⟩ : Ev E (pair (pair v z.w) i.w) z.a (table two) sf 3) (ev_snd (upto_sized i.ok))
    fun _ _ a b => ⟨b.1 ▸ a i.a, (Nat.mul_le_mul_left 2 b.2).trans (by omega)⟩) fun u e => hb ⟨_, u, e⟩) (by omega)
abbrev sideCode (M : ℕ) (k b c' c : Code) : Code := nextCode (claimsCode c' (.comp (.pair .fst (.pair .snd k)) c))
  (.pair (.num 1) (.pair (.pair (.num 1) (.pair (.comp (fill (.num M) (.comp b (ap .get sf .snd))) .fst) (.comp .fst ss)))
    (.comp .snd ss)))
section
variable {p : Pairs Fp} {x y : ℕ → Fp} (hM : M ≤ 2 ^ 19) (hn : Ev E v n (upto M) c' m')
include hM hn
theorem Lifted.tell (h : ∀ i : Held (upto M), i.a < n → Ev E (pair v i.w) (p.map fun y => (y.1 i.a, y.2 i.a), x i.a)
      (_root_.Cost.both (many two 127) fp) c m) :
    Lifted E v (reveal n p x) (capped M fp) (sideCode M (.num 0) .fst c' c) (M * (m + 800) + m' + 800) M :=
  ((claims (mask := none) (p := p) (x := x) (m := m + 5 + 1) hM hn fun i l => (h i l).comp fun u e =>
    ⟨pair u.fst (pair u.snd (num 0)), 5, rfl, ⟨e.1, e.2, rfl⟩, le_rfl⟩).map
    (ev_side .fst Prod.fst rfl (fun z => ⟨_, 1, rfl, z.ok.1, le_rfl⟩) hM)).le (by simp only [Nat.mul_add]; omega) le_rfl
theorem Lifted.masked {b : Bool} (h : ∀ i : Held (upto M), i.a < n → Ev E (pair v i.w) (p.map fun y => (y.1 i.a, y.2 i.a), x i.a)
      (_root_.Cost.both (many two 127) fp) c m) :
    Lifted E v (maskedOpen b n p x) (capped M fp) (sideCode M (.pair (.num 1) (.num b.toNat)) .snd c' c) (M * (m + 800) + m' + 800) M :=
  ((claims (mask := some b) (p := p) (x := x) (m := m + 9 + 1) hM hn fun i l => (h i l).comp (m' := 9) fun u e =>
    ⟨pair u.fst (pair u.snd (pair (num 1) (num b.toNat))), 1 + (1 + (2 + (b.toNat.size + 1) + 1) + 1) + 1, rfl,
      ⟨e.1, e.2, rfl, rfl, Small.out b⟩, by cases b <;> decide⟩).map
    (ev_side .snd Prod.snd rfl (fun z => ⟨_, 1, rfl, z.ok.2, le_rfl⟩) hM)).le (by simp only [Nat.mul_add]; omega) le_rfl
theorem Lifted.times (h : ∀ i : Held (upto M), i.a < n → Ev E (pair v i.w) (x i.a, y i.a) two c m) :
    Lifted E v (mulShared n x y) (capped M fp) (sideCode M (.pair (.num 1) (.num 0)) .snd c' (.pair (.pair c (.num 0)) (.num 0)))
          (M * (m + 804) + m' + 800) M :=
  masked (b := false) (p := [(x, y)]) (x := 0) (m := m + 4) hM hn fun i l => (((h i l).two (evNil (r := two) (k := 0))).two (ev_num 0 1)).as
    fun _ ⟨_, _, e, ⟨_, _, e', a, b⟩, g⟩ => by
      subst e; subst e'; exact ⟨(many.cons a b).le (by simp), g.1, g.2.trans (by omega)⟩
end

def Halt.front : Halt α → Program Fp α
  | none => .fail | some (none, s) => .step s.2.reverse fun _ => .fail | some (some b, _) => .done b.1
abbrev reachCode (c : Code) : Code := onSome (.comp c (.pair .fst (.pair .snd (.pair (.num 0) (.pair (.num 0) (.num 0))))))
  (.pair (.num 1) (.num 0)) (onSome fs (.pair (.num 2) (walk (.comp .snd ss) (.num 0) (.pair .snd (.comp .snd .fst))))
    (.pair (.num 0) fs))
theorem Lifted.reach {p : Program Fp α} {r : _root_.Cost.Rep α} (h : Lifted E v p r c m d) (hd : d ≤ 2 ^ 19) (k : Held known) :
    Ev E (pair v k.w) (Code.reach k.a.1 k.a.2 0 p) (ahead r) (reachCode c) (m + 2 ^ 25) := by
  have h0 := Ev.shift (u := pair v k.w) (c := .pair .fst (.pair .snd (.pair (.num 0) (.pair (.num 0) (.num 0))))) (m := 9) rfl
    (h.out 0 (by omega) ⟨(k.a, 0, 0, []), pair k.w (pair (num 0) (pair (num 0) (num 0))), k.ok, ⟨rfl, Nat.zero_le _⟩,
      ⟨(inferInstance : Blank (table (sized 21)) 0).out, many_nil.2 rfl⟩, fun _ => le_rfl, le_rfl⟩)
  refine Ev.as (e := Halt.front (go k.a.1 k.a.2 p 0 (0, []))) (r := ahead r) (Ev.le (Ev.caseOption Halt.front h0
    (m' := 4) ⟨_, _, rfl, rfl, le_rfl⟩ (m'' := 2 ^ 25 - 30) fun y => Ev.le (Ev.caseOption (fun x => Halt.front (some (x, y.a.2)))
      (⟨_, 3, rfl, y.ok.1, le_rfl⟩ : Ev E _ y.a.1 _ fs 3) (m' := 2 ^ 25 - 60) ?_ (m'' := 5) fun b => ⟨_, _, rfl, ⟨rfl, b.ok.1⟩, le_rfl⟩)
      (by omega)) (by omega)) fun w e => ?_
  · have h1 : Ev E (pair (pair v k.w) y.w) y.a.2.2 (many claim (2 ^ 19)) (.comp .snd ss) 5 := ⟨_, _, rfl, y.ok.2.1.2, le_rfl⟩
    have h2 : Ev E (pair (pair v k.w) y.w) y.a.2.2.reverse (many claim (2 ^ 19)) _ _ := inferInstance
    exact Ev.le (h2.tag 2 fun _ u => ⟨rfl, u⟩) (by decide +kernel)
  · have := go_reach k.a.1 k.a.2 p 0 (0, []) (Nat.zero_le _) fun _ _ => rfl
    rw [Nat.sub_zero] at this
    generalize Code.reach k.a.1 k.a.2 0 p = q at this ⊢
    cases q with
    | done b => obtain ⟨_, _, g⟩ := this; rw [g] at e; exact e
    | fail => rw [show go _ _ _ _ _ = none from this] at e; exact e
    | step l _ => obtain ⟨_, g⟩ := this; rw [g] at e; simpa [Halt.front, ahead] using e
end MoulinMajority.Adaptive.Code.Replay
