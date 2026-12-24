import RimeCapped.Keygen.Proof.DrawMove
import RimeCapped.Keygen.Proof.RoleLink
noncomputable section
namespace RimeCapped.Keygen.Hops.Couple.Two
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {c c' : Core G} {W W' : Tab (Below T)}
theorem left_mono (made : ∀ m, c'.made m = none → c.made m = none) (star : c'.star = none → c.star = none)
    (past : ∀ m, m ∉ c'.past → m ∉ c.past) (kem : ∀ m, c'.kem m = none → c.kem m = none)
    (si : c'.image = none → ∀ ms, c'.star = some ms → Honest ld → c.star = none ∧ ms ld ∉ c.past ∨ c.image = none ∧ c.star = some ms)
    (enc : ∀ ms a b, c'.star = some ms → Honest a → ¬ c'.sent a b → c.star = none ∧ ms a ∉ c.past ∨ c.star = some ms ∧ ¬ c.sent a b)
    (z : Addr T) : Left C' ld c' z → Left C' ld c z := by
  refine addr_cases (P := fun z => Left C' ld c' z → Left C' ld c z) (fun _ p => p) (fun m x p => ?_) (fun m V x p => ?_) (fun x a b p => ?_) z
  · cases x
    case coin => exact made m p
    case root => exact ⟨star p.1, past m p.2⟩
    case seed => exact ⟨p.1, star p.2.1, past m p.2.2⟩
    case opening =>
      rcases p with p | ⟨i, ms, j, k, rfl⟩
      · exact .inl ⟨star p.1, past m p.2⟩
      · exact (si i ms j k).imp id fun h => ⟨h.1, ms, h.2, k, rfl⟩
  · cases x
    case kem => exact kem m p
    case m =>
      rcases p with p | ⟨ms, a, b, i, j, k, rfl, rfl, l⟩
      · exact .inl ⟨star p.1, past m p.2⟩
      · exact (enc ms a b i j l).imp id fun h => ⟨ms, a, b, h.1, j, k, rfl, rfl, h.2⟩
    all_goals exact p
  · cases x <;> first | exact p | exact (a _ _ rfl).elim | exact (b _ _ _ rfl).elim
theorem right_mono (mine : c'.mine = none → c.mine = none) (star : c'.star = none → c.star = none) (image : c'.image = none → c.image = none)
    (kem : ∀ m, c'.kem m = none → c.kem m = none) (sent : ∀ a j, ¬ c'.sent a j → ¬ c.sent a j) (z : Addr T) : Right c' z → Right c z := by
  rcases z with z | x
  · exact id
  · cases x <;> first | exact mine | exact star | exact image | exact kem _ | exact sent _ _ | exact id
theorem Tied.same (r : Tied C' ld c W W') (pid : c'.pid = c.pid) (made : c'.made = c.made) (mine : c'.mine = c.mine) (star : c'.star = c.star)
    (kem : c'.kem = c.kem) (image : c'.image = c.image) (past : ∀ m, m ∉ c'.past → m ∉ c.past) (sent : ∀ a j, ¬ c'.sent a j → ¬ c.sent a j) :
    Tied C' ld c' W W' := by
  refine r.step ⟨by rw [pid, made]; exact r.sane.made, by rw [star, made]; exact r.sane.seat, by rw [star, image]; exact r.sane.image,
    by rw [mine, made]; exact r.sane.mine, by rw [kem, made]; exact r.sane.kem⟩ (fun z z' k => .inl ?_)
    (left_mono (by simp [made]) (by simp [star]) past (by simp [kem]) (fun i ms j _ => .inr ⟨image ▸ i, star ▸ j⟩)
      fun ms a b i _ k => .inr ⟨star ▸ i, sent a b k⟩) (right_mono (by simp [mine]) (by simp [star]) (by simp [image]) (by simp [kem]) sent)
  cases k with
  | plain _ p => exact .plain _ (Grows.plain ⟨by simp [mine], by simp [star]⟩ _ p)
  | coin m i => exact .coin m (mine ▸ i)
  | root ms a i j => exact .root ms a (star ▸ i) j
  | seed ms i j => exact .seed ms (star ▸ i) j
  | si ms V i j k => exact .si ms V (star ▸ i) j (image ▸ k)
  | kem m V i => exact .kem m V (kem ▸ i)
theorem Tied.made {s : Box' T} {m i pid mine x} (r : Tied C' ld (core s) W W') (g : MakeOk s m i pid mine) :
    Tied C' ld (core (madeBox s m i pid mine x)) W W' := by
  have up (n) (h : (s.made n).isSome) : (core (madeBox s m i pid mine x)).made n = s.made n :=
    update_of_ne (fun e => by simp [e, g.1] at h) ..
  have up' (n) (h : (s.made n).isSome) : ((core (madeBox s m i pid mine x)).made n).isSome := by rw [up n h]; exact h
  have mi : (core (madeBox s m i pid mine x)).mine = if mine then some m else s.mine := rfl
  have gr (n) (e : s.mine = some n) : (core (madeBox s m i pid mine x)).mine = some n := by
    cases mine
    · exact e
    · simp [(g.2.2.2.2 rfl).1] at e
  refine r.step ⟨fun n j => ⟨?_, rfl⟩, fun ms a j k => ?_, r.sane.image, fun n j => ?_, fun n V j => up' n (r.sane.kem n V j)⟩ (fun z z' k => ?_)
    (left_mono (fun n j => ?_) id (fun _ => id) (fun _ => id) (fun i _ j _ => .inr ⟨i, j⟩) fun _ _ _ i _ k => .inr ⟨i, k⟩)
    (right_mono (fun j => ?_) id id (fun _ => id) fun _ _ => id)
  · by_cases k : n = m
    · exact k ▸ g.2.1
    · exact (r.sane.made n (by simpa [core, madeBox, k] using j)).1
  · have := r.sane.seat ms a j k
    rw [up _ (by cases h : s.made (ms a) <;> simp_all [core])]; exact this
  · cases mine
    · exact up' n (r.sane.mine n j)
    · obtain rfl : m = n := Option.some.inj j
      simp [core, madeBox]
  · cases k with
    | plain _ p => exact .inl (.plain _ (Grows.plain (by exact ⟨gr, fun _ => id⟩) _ p))
    | coin n j =>
      cases mine
      · exact .inl (.coin n j)
      · obtain rfl : m = n := Option.some.inj j
        exact .inr ⟨g.1, (g.2.2.2.2 rfl).1⟩
    | root ms a j k => exact .inl (.root ms a j k)
    | seed ms j k => exact .inl (.seed ms j k)
    | si ms V j k l => exact .inl (.si ms V j k l)
    | kem n V j => exact .inl (.kem n V j)
  · by_contra h; have := up' n (Option.isSome_iff_ne_none.2 h); simp [j] at this
  · cases mine
    · exact j
    · simp [mi] at j
theorem Tied.ek {m V} (r : Tied C' ld c W W') (a : c.kem m = none) (b : (c.made m).isSome) :
    Tied C' ld { c with kem := update c.kem m (some V) } W W' := by
  have n (k) (h : update c.kem m (some V) k = none) : c.kem k = none := by
    by_cases e : k = m
    · exact e ▸ a
    · simpa [e] using h
  refine r.step ⟨r.sane.made, r.sane.seat, r.sane.image, r.sane.mine, fun k U j => ?_⟩ (fun z z' k => ?_)
    (left_mono (fun _ => id) id (fun _ => id) n (fun i _ j _ => .inr ⟨i, j⟩) fun _ _ _ i _ k => .inr ⟨i, k⟩)
    (right_mono id id id n fun _ _ => id)
  · by_cases e : k = m
    · exact e ▸ b
    · exact r.sane.kem k U (by simpa [e] using j)
  · cases k with
    | plain _ p => exact .inl (.plain _ (Grows.plain ⟨fun _ => id, fun _ => id⟩ _ p))
    | coin n j => exact .inl (.coin n j)
    | root ms a j k => exact .inl (.root ms a j k)
    | seed ms j k => exact .inl (.seed ms j k)
    | si ms V j k l => exact .inl (.si ms V j k l)
    | kem k U j =>
      by_cases e : k = m
      · subst e; exact .inr ⟨a, a⟩
      · exact .inl (.kem k U (by simpa [e] using j))
theorem Tied.star {ms} (r : Tied C' ld c W W') (a : c.star = none) (b : ∀ a, Honest a → ms a ∉ c.past ∧ (c.made (ms a)).map (·.1) = some a) :
    Tied C' ld { c with star := some ms } W W' := by
  refine r.step ⟨r.sane.made, fun _ k j h => ?_, by simp, r.sane.mine, r.sane.kem⟩ (fun z z' k => ?_)
    (left_mono (fun _ => id) (fun _ => a) (fun _ => id) (fun _ => id) (fun _ _ j k => .inl ⟨a, ?_⟩) fun _ k _ j h _ => .inl ⟨a, ?_⟩)
    (right_mono id (fun _ => a) id (fun _ => id) fun _ _ => id)
  · obtain rfl := Option.some.inj j; exact (b k h).2
  · cases k with
    | plain _ p => exact .inl (.plain _ (Grows.plain (by exact ⟨fun _ => id, by simp [a]⟩) _ p))
    | coin n j => exact .inl (.coin n j)
    | root _ k j h => obtain rfl := Option.some.inj j; exact .inr ⟨⟨a, (b k h).1⟩, a⟩
    | seed _ j h => obtain rfl := Option.some.inj j; exact .inr ⟨⟨rfl, a, (b ld h).1⟩, a⟩
    | si _ V j k l => simp [r.sane.image a] at l
    | kem k U j => exact .inl (.kem k U j)
  · obtain rfl := Option.some.inj j; exact (b ld k).1
  · obtain rfl := Option.some.inj j; exact (b k h).1
theorem Tied.image {ms V} (r : Tied C' ld c W W') (a : c.image = none) (b : c.star = some ms) : Tied C' ld { c with image := some V } W W' := by
  refine r.step ⟨r.sane.made, r.sane.seat, by simp [b], r.sane.mine, r.sane.kem⟩ (fun z z' k => ?_)
    (left_mono (fun _ => id) id (fun _ => id) (fun _ => id) (by simp) fun _ _ _ i _ k => .inr ⟨i, k⟩)
    (right_mono id id (fun _ => a) (fun _ => id) fun _ _ => id)
  cases k with
  | plain _ p => exact .inl (.plain _ (Grows.plain ⟨fun _ => id, fun _ => id⟩ _ p))
  | coin n j => exact .inl (.coin n j)
  | root ms a j k => exact .inl (.root ms a j k)
  | seed ms j k => exact .inl (.seed ms j k)
  | si ms _ j k l => exact .inr ⟨.inr ⟨a, ms, j, k, rfl⟩, a⟩
  | kem k U j => exact .inl (.kem k U j)
theorem tied_fresh (x) (s : List (Fin G.W.qRun × Dig)) : Tied C' ld (core (fresh T x)) (seen' ((fun _ => none, s, fun _ => none) : State' T _)) fun _ => none := by
  refine ⟨⟨by simp [core, fresh], by simp [core, fresh], fun _ => rfl, by simp [core, fresh], by simp [core, fresh]⟩, fun z z' k => ?_,
    fun z _ => seen_empty z, fun _ _ => rfl⟩
  rw [seen_empty, ← k.type]
end RimeCapped.Keygen.Hops.Couple.Two
