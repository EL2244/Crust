import Refine.StatelessKeygen.Statement.Restart
/-! # What readers give -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical
variable {α β : Type}

/-- Each value that the reader gives has P. -/
def Yields (p : Reads α) (P : α → Prop) : Prop := ∀ x a y, p x = some (a, y) → P a
theorem Yields.bind {p : Reads α} {f : α → Reads β} {P Q} (h : Yields p P) (g : ∀ a, P a → Yields (f a) Q) :
    Yields (p >>= f) Q := fun x b y e => by
  obtain ⟨⟨a, z⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 (show (p x).bind _ = _ from e)
  exact g a (h x a z e1) z b y e2
theorem Yields.pure {a : α} {P : α → Prop} (h : P a) : Yields (pure a) P := fun _ _ _ e => by cases e; exact h
theorem Yields.map {p : Reads α} {f : α → β} {P} {Q : β → Prop} (h : Yields p P) (g : ∀ a, P a → Q (f a)) :
    Yields (f <$> p) Q := h.bind fun a ha => .pure (g a ha)
theorem Yields.any (p : Reads α) : Yields p fun _ => True := fun _ _ _ _ => trivial
theorem Yields.mono {p : Reads α} {P Q : α → Prop} (h : Yields p P) (g : ∀ a, P a → Q a) : Yields p Q :=
  fun x a y e => g a (h x a y e)
theorem Yields.all {p : Reads α} {P} (h : Yields p P) {x a} (e : p.all x = some a) : P a := by
  obtain ⟨⟨b, z⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e2
  cases e2; exact h x b z e1
theorem y_refuse {P : α → Prop} : Yields refuse P := fun _ _ _ e => nomatch e
theorem y_must {Q : Prop} : Yields (must Q) fun _ => Q := fun _ _ _ e => by
  unfold must at e; split_ifs at e; assumption
theorem y_take (n : ℕ) : Yields (take n) (·.length = n) := fun _ _ _ e => by
  unfold take at e; split_ifs at e with c; cases e; simpa using c
theorem number_lt : ∀ x : Bytes, number x < 256 ^ x.length
  | [] => by simp [number]
  | b :: x => by
    have := number_lt x; have := b.isLt
    simp only [number, List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ] at *
    omega
theorem y_byte : Yields byte (· < 256) := (y_take 1).map fun a h => by simpa [h] using number_lt a
theorem y_party : Yields party (· < 4) := (Yields.any _).bind fun _ _ => y_must.bind fun _ h => .pure h
theorem y_times {p : Reads α} {P} (h : Yields p P) : ∀ n, Yields (times p n) fun l => l.length = n ∧ ∀ a ∈ l, P a
  | 0 => .pure (by simp)
  | n + 1 => h.bind fun a ha => (y_times h n).bind fun l hl => .pure ⟨by simp [hl.1], by simpa [ha] using hl.2⟩
theorem y_upTo {p : Reads α} {P} (h : Yields p P) (cap : ℕ) : Yields (upTo cap p) (UpTo cap P) :=
  (Yields.any _).bind fun n _ => y_must.bind fun _ c => (y_times h n).mono fun _ g => ⟨g.1 ▸ c, g.2⟩
theorem y_maybe {p : Reads α} {P} (h : Yields p P) : Yields (maybe p) (∀ a ∈ ·, P a) :=
  (Yields.any _).bind fun b _ => by
    cases b
    exacts [.pure nofun, h.map fun a ha b e => by cases e; exact ha]
theorem y_both {p : Reads α} {r : Reads β} {P Q} (h : Yields p P) (g : Yields r Q) : Yields (both p r) fun x => P x.1 ∧ Q x.2 :=
  h.bind fun _ ha => g.bind fun _ hb => .pure ⟨ha, hb⟩
theorem y_mapM {ι : Type} {p : ι → Reads α} {P : ι → α → Prop} (h : ∀ i, Yields (p i) (P i)) :
    ∀ l : List ι, Yields (l.mapM p) (List.Forall₂ P l)
  | [] => .pure .nil
  | i :: l => by
    rw [List.mapM_cons]
    exact (h i).bind fun _ ha => (y_mapM h l).bind fun _ hl => .pure (.cons ha hl)
theorem y_values (cap : ℕ) : Yields (values cap) (·.length ≤ cap) :=
  (Yields.any _).bind fun _ _ => y_must.bind fun _ c => (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ =>
    .pure (by simpa using c)
theorem y_sigs : Yields Sigs.read Sigs.Fits := y_upTo (y_both y_party (y_take _)) 4
theorem y_certificate : Yields Certificate.read Certificate.Fits :=
  y_sigs.bind fun _ a => (y_take _).bind fun _ b => (y_take _).bind fun _ c => .pure ⟨a, b, c⟩
theorem y_header : Yields Header.read Header.Whole :=
  y_party.bind fun i hi => y_byte.bind fun _ hd =>
    (y_mapM (P := fun l (b : Bytes) => b.length = 64 ∧ (l = i → b = zeros 64)) (fun l => by
      split_ifs with c
      exacts [.pure ⟨by simp [zeros], fun _ => rfl⟩, (y_take 64).mono fun _ h => ⟨h, fun e => absurd e c⟩]) _).bind fun t ht =>
    (y_upTo (y_take 64) 3).bind fun _ hs => (y_take _).bind fun _ sg => .pure <| by
      have l : t.length = 4 := by simpa using ht.length_eq.symm
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, t = [a, b, c, d] := match t, l with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.forall₂_cons, List.Forall₂.nil] at ht
      refine ⟨⟨hi, hs.1, sg⟩, hd, rfl, by simp [Each, ht], ?_, hs.2⟩
      dsimp only
      interval_cases i <;> simp [ht]
theorem y_list : Yields Listed.read Listed.Whole := y_upTo y_header 4

/-- The lists, certificates and signatures of a step have their sizes. -/
def Sized : Step → Prop
  | .list L .. | .forward L _ => L.Whole
  | .commit c .. => ∀ x ∈ c, x.Fits
  | .cubes c _ => c.Fits
  | .repair L _ _ _ s c => L.Whole ∧ s.Fits ∧ c.Fits
  | _ => True
theorem y_step : Yields Step.read Sized := (Yields.any _).bind fun k _ => by
  have lf : Yields listFields (·.1.Whole) := (y_both y_list (Yields.any _)).mono fun _ h => h.1
  split
  · exact .pure trivial
  · exact (Yields.any _).map fun _ _ => trivial
  · exact lf.bind fun ⟨_, _, _, _⟩ h => .pure h
  · exact y_list.bind fun _ h => (Yields.any _).bind fun _ _ => .pure h
  · exact (y_maybe y_certificate).bind fun _ h => (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure h
  · exact (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure trivial
  · exact (Yields.any _).map fun _ _ => trivial
  · exact .pure trivial
  · exact y_sigs.bind fun _ h => (Yields.any _).bind fun _ _ => .pure h
  · exact (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure trivial
  · exact (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure trivial
  · exact (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure trivial
  · exact lf.bind fun ⟨_, _, _, _⟩ h => (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ =>
      y_sigs.bind fun _ a => y_sigs.bind fun _ b => .pure ⟨h, a, b⟩
  · exact (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure trivial
  · exact .pure trivial
  · exact y_refuse
def SizedRequest : Request → Prop
  | .one s | .on _ s => Sized s
  | .whole l => ∀ s ∈ l, Sized s
theorem request_sized {x r} (e : Request.read x = some r) : SizedRequest r := by
  unfold Request.read Request.bare at e
  generalize unstamped x = x at e
  split_ifs at e <;> obtain ⟨a, h, rfl⟩ := Option.map_eq_some_iff.1 e
  · exact ((y_both (Yields.any _) y_step).all h).2
  · refine Yields.all (P := (∀ s ∈ ·, Sized s)) ((Yields.any _).bind fun n _ => (Yields.any _).bind fun _ _ =>
      (y_mapM (P := fun _ s => Sized s) (fun k => (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ z s y g => ?_) _).mono
        fun l hl s hs => ?_) h
    · obtain ⟨b, hb, g⟩ := Option.map_eq_some_iff.1 g
      cases g; exact y_step.all hb
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact (List.forall₂_iff_get.1 hl).2 i (hl.length_eq ▸ hi) hi
  · exact y_step.all h
theorem y_delivery : Yields Delivery.read (·.finals.Fits) :=
  y_sigs.bind fun _ h => (Yields.any _).bind fun _ _ => (Yields.any _).bind fun _ _ => .pure h

/-! ## The disk -/

theorem mem_others {a b l : ℕ} : l ∈ others a b ↔ l < 4 ∧ l ≠ a ∧ l ≠ b := by simp [others]
theorem putAll_some {keys : List (ℕ × ℕ)} {body : Bytes} {h : Held} {i l y} (e : h.putAll keys body i l = some y) :
    h i l = some y ∨ ∃ x ∈ keys.zipIdx, x.1 = (i, l) ∧ y = block body x.2 := by
  unfold Held.putAll at e
  generalize keys.zipIdx = z at e ⊢
  induction z generalizing h with
  | nil => exact .inl e
  | cons a z ih =>
    rcases ih e with g | ⟨x, hx, g⟩
    · simp only [Held.put] at g
      split_ifs at g with c
      exacts [.inr ⟨a, by simp, c.symm, by cases g; rfl⟩, .inl g]
    · exact .inr ⟨x, by simp [hx], g⟩
theorem putAll_isSome {keys : List (ℕ × ℕ)} {body : Bytes} {h : Held} {i l} (e : (i, l) ∈ keys) :
    (h.putAll keys body i l).isSome := by
  have k (z : List ((ℕ × ℕ) × ℕ)) (h : Held) (g : (h i l).isSome ∨ ∃ x ∈ z, x.1 = (i, l)) :
      (z.foldl (fun h x => h.put x.1 (block body x.2)) h i l).isSome := by
    induction z generalizing h with
    | nil => simpa using g
    | cons a z ih =>
      refine ih _ ?_
      by_cases c : (i, l) = a.1
      · exact .inl (by simp [Held.put, c])
      · rcases g with g | ⟨x, hx, g⟩
        · exact .inl (by simpa [Held.put, c] using g)
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [absurd g.symm c, .inr ⟨x, hx, g⟩]
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem e
  exact k _ _ (.inr ⟨(_, n), List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hn, e]), rfl⟩)
theorem zip_mem {keys : List α} {x : α × ℕ} (h : x ∈ keys.zipIdx) : x.1 ∈ keys ∧ x.2 < keys.length := by
  obtain ⟨g, e⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 (show (x.1, x.2) ∈ _ from h))
  exact ⟨e ▸ List.getElem_mem g, g⟩
theorem block_length {body : Bytes} {k : ℕ} (h : 32 * (k + 1) ≤ body.length) : (block body k).length = 32 := by
  simp only [block, List.length_take, List.length_drop]; omega
theorem y_held (me : ℕ) : Yields (readHeld me) fun x => HeldAt me x.1 x.2 :=
  y_list.bind fun L hL => (y_take _).bind fun x hx => .pure ⟨hL, fun i l => ⟨⟨fun g => by
    obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 g
    rcases putAll_some g with g | ⟨z, hz, e, -⟩
    · cases g
    · exact e ▸ (zip_mem hz).1, putAll_isSome⟩, fun y g => by
    rcases putAll_some g with g | ⟨z, hz, -, rfl⟩
    · cases g
    · have := (zip_mem hz).2; exact block_length (by omega)⟩⟩
theorem lookup_of {P : ℕ → ℕ × β → Prop} (hP : ∀ i x, P i x → x.1 = i) {l : List ℕ} {r : List (ℕ × β)}
    (h : List.Forall₂ P l r) {i b} (e : r.lookup i = some b) : i ∈ l ∧ P i (i, b) := by
  induction h with
  | nil => cases e
  | @cons a x _ _ g _ ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons] at e
    split at e
    · rename_i c
      obtain rfl : i = k := by simpa using c
      cases e
      obtain rfl : i = a := hP _ _ g
      exact ⟨by simp, g⟩
    · exact ⟨by simp [(ih e).1], (ih e).2⟩
theorem givers_mem {j W : ℕ} (hj : j < 4) (h : W ∈ others j j) : (givers j W).1 ∈ others j W ∧ (givers j W).2 ∈ others j W := by
  obtain ⟨a, b, -⟩ := mem_others.1 h
  interval_cases j <;> interval_cases W <;> first | exact absurd rfl b | decide
/-- The sizes of a final state, apart from the clause on equal hashes. -/
def LastSized (j : ℕ) (l : Last) : Prop :=
  l.finals.Fits ∧ ∀ W g, ∀ x ∈ l.sets W g, W ∈ others j j ∧ g ∈ others j W ∧ IsSet x.1
theorem y_set {lower} (h : ∀ x ∈ lower, IsSet x.1) : Yields (readSet lower) (∀ x ∈ ·, IsSet x.1) :=
  (Yields.any _).bind fun _ _ => by
    split
    · exact .pure nofun
    · exact (Yields.any _).bind fun _ _ => y_must.bind fun _ c => (Yields.any _).bind fun _ _ =>
        .pure fun _ e => by cases e; exact c
    · exact (Yields.any _).bind fun _ _ => .pure h
    · exact y_refuse
theorem y_last {j : ℕ} (hj : j < 4) : Yields (Last.read j) (LastSized j) :=
  (Yields.any _).bind fun _ _ => y_sigs.bind fun _ hs =>
    (y_mapM (P := fun W (x : ℕ × _ × _) => x.1 = W ∧ (∀ y ∈ x.2.1, IsSet y.1) ∧ ∀ y ∈ x.2.2, IsSet y.1) (fun _ =>
      (y_set (lower := none) (by simp)).bind fun _ a => (y_set a).bind fun _ b => .pure ⟨rfl, a, b⟩) _).bind fun _ h =>
    (Yields.any _).bind fun _ _ => .pure ⟨hs, fun W g x e => by
      obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨m, -, a, b⟩ := lookup_of (fun _ _ h => h.1) h e1
      split_ifs at e2 with c d
      exacts [⟨m, c ▸ (givers_mem hj m).1, a x e2⟩, ⟨m, d ▸ (givers_mem hj m).2, b x e2⟩]⟩
/-- The sizes of a disk, apart from those of the replies and the clause on equal hashes. -/
structure DiskSized (d : Disk) : Prop where
  head : d.draw < 4 ∧ d.σ.length = 64
  named : d.named.length ≤ 64 ∧ Each 64 d.named
  parts : ∀ j, ∀ x ∈ d.parts j, j ∈ others d.me d.me ∧ x.p.length = 32
  mark : ∀ m ∈ d.mark, HeldAt d.me m.1 m.2.1 ∧ m.2.2.Fits
  commits : ∀ m ∈ d.commits, HeldAt d.me m.1 m.2.1 ∧ m.2.2.Fits
  last : ∀ l ∈ d.last, LastSized d.me l
theorem head_sized {C : Calls} {x d} (e : C.readHead x = .ok d) :
    d.me < 4 ∧ d.draw < 4 ∧ d.σ.length = 64 ∧ d = .start d.rules d.π d.me d.draw d.lost d.σ := by
  unfold Calls.readHead at e
  dsimp only at e
  split_ifs at e with c
  cases e
  exact ⟨c.2.2.1, c.2.2.2.1, by simp only [Disk.start, List.length_take, List.length_drop]; omega, rfl⟩
theorem disk_sized {C : Calls} {x d} (e : C.readDisk x = .ok d) : DiskSized d := by
  unfold Calls.readDisk at e
  cases h : C.readHead x with
  | error _ => rw [h] at e; cases e
  | ok b =>
    obtain ⟨h1, h2, h3, -⟩ := head_sized h
    rw [h] at e
    change (if _ then _ else _) = _ at e
    split_ifs at e
    cases g : b.readBody.all ((x.take (x.length - 64)).drop 199) <;> rw [g] at e <;> cases e
    refine Yields.all ((y_upTo (y_take 64) 64).bind fun _ hn =>
      (y_mapM (P := fun j (y : ℕ × Option Part) => y.1 = j ∧ ∀ z ∈ y.2, z.p.length = 32) (fun _ =>
        (y_maybe ((Yields.any _).bind fun _ _ => (y_take 32).bind fun _ a => .pure a)).map fun _ a => ⟨rfl, a⟩) _).bind fun _ hp =>
      (y_maybe (P := fun m => HeldAt b.me m.1 m.2.1 ∧ m.2.2.Fits)
        ((y_held _).bind fun _ a => y_certificate.bind fun _ c => .pure ⟨a, c⟩)).bind fun _ hm =>
      (y_maybe (P := fun m => HeldAt b.me m.1 m.2.1 ∧ m.2.2.Fits)
        ((y_held _).bind fun _ a => y_sigs.bind fun _ c => .pure ⟨a, c⟩)).bind fun _ hc =>
      (y_maybe (y_last h1)).bind fun _ hl => .pure ⟨⟨h2, h3⟩, hn, fun j y e => ?_, hm, hc, hl⟩) g
    obtain ⟨m, -, a⟩ := lookup_of (fun _ _ h => h.1) hp (Option.join_eq_some_iff.1 e)
    exact ⟨m, a y rfl⟩

end Refine.StatelessKeygen.Restart
