import Refine.Frazil.Statement.Ends
import Refine.Frazil.Proof.Profile.Facts
/-! # The draws end on rich streams -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Common (Bytes)
open Refine.Mldsa (read)

namespace Rich
/-! ## Values of options -/
theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} (h : x.isSome) (hf : ∀ a, x = some a → (f a).isSome) : (x.bind f).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h
  exact hf a rfl
theorem bind_some' {α β : Type} {x : Option α} {f : α → Option β} (h : x.isSome) (hf : ∀ a, (f a).isSome) : (x >>= f).isSome :=
  bind_some h fun a _ => hf a
theorem map_some {α β : Type} {x : Option α} {f : α → β} (h : x.isSome) : (x.map f).isSome := by simpa using h
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact bind_some' (h a (by simp)) fun _ => bind_some' (mapM_some fun x hx => h x (by simp [hx])) fun _ => rfl
theorem foldlM_some {α β : Type} {f : β → α → Option β} : ∀ {l : List α} {s : β}, (∀ s, ∀ x ∈ l, (f s x).isSome) → (l.foldlM f s).isSome
  | [], _, _ => rfl
  | a :: l, s, h => by
    rw [List.foldlM_cons]
    exact bind_some' (h s a (by simp)) fun _ => foldlM_some fun s x hx => h s x (by simp [hx])
/-- An answer or a refusal is there. -/
def There {α : Type} (x : Try α) : Prop := (x.run).isSome
theorem there_pure {α : Type} (a : α) : There (pure a) := rfl
theorem there_must {α : Type} (e) (x : Option α) : There (must e x) := rfl
theorem there_drawn {α : Type} {x : Option α} (h : x.isSome) : There (drawn x) := map_some h
theorem there_bind {α β : Type} {x : Try α} {f : α → Try β} (h : There x) (hf : ∀ a, There (f a)) : There (x >>= f) := by
  refine bind_some' h fun a => ?_
  cases a with
  | ok a => exact hf a
  | error e => rfl
theorem there_throw {α : Type} (e : seed_engine.Abort) : There (throw e : Try α) := rfl
theorem there_foldlM {α β : Type} {f : β → α → Try β} (h : ∀ s x, There (f s x)) : ∀ (l : List α) (s : β), There (l.foldlM f s)
  | [], _ => rfl
  | a :: l, s => by rw [List.foldlM_cons]; exact there_bind (h s a) (there_foldlM h l)

/-! ## Draws -/
section
variable {t : Tape} (h : RichTape t)
include h
theorem manyQ : ∀ n i, (manyBelowQ t n i).isSome
  | 0, _ => rfl
  | n + 1, i => bind_some (h.1 i).1 fun _ _ => map_some (manyQ n _)
theorem manyP : ∀ n i, (Large.manyBelowP t n i).isSome
  | 0, _ => rfl
  | n + 1, i => bind_some (h.1 i).2.1 fun _ _ => map_some (manyP n _)
theorem manyM {m : ℕ} (a : 2 ≤ m) (b : m < 2 ^ 31) : ∀ n i, (manyBelowM m t n i).isSome
  | 0, _ => rfl
  | n + 1, i => bind_some ((h.1 i).2.2 m a b) fun _ _ => map_some (manyM a b n _)
end
theorem number_zero (i n : ℕ) : number (read (fun _ => 0) i n) = 0 := by
  have : (read (fun _ => 0) i n).map Fin.val = List.replicate n 0 := by
    refine List.eq_replicate_iff.2 ⟨by simp [Mldsa.read], fun x hx => ?_⟩
    simp [Mldsa.read] at hx
    exact hx.2
  rw [number, this, Nat.ofDigits_replicate_zero]
theorem halves_zero (n : ℕ) : (halves (fun _ => 0) n).length = 2 * n := by
  unfold halves
  rw [List.filter_eq_self.2 (by simp; omega)]
  simp [List.length_flatMap, mul_comm]
theorem zero_rich : RichTape fun _ => 0 := by
  refine ⟨fun i => ⟨?_, ?_, fun m a b => ?_⟩, 640, by rw [halves_zero]⟩
  · rw [belowQ, dif_pos ⟨0, by rw [triple, number_zero]; decide⟩]; rfl
  · rw [Large.belowP, dif_pos ⟨0, by rw [number_zero]; decide⟩]; rfl
  · have : 0 < roomM m := by
      unfold roomM widthM
      refine Nat.mul_pos (Nat.div_pos ?_ (by omega)) (by omega)
      split_ifs <;> omega
    simp only [belowM]
    rw [dif_pos ⟨0, by rwa [number_zero]⟩]; rfl
theorem whole (p : Profile) : 2 ≤ M₀ p ∧ M₀ p < 2 ^ 31 := by have := Proof.M₀_le p; omega
theorem last {p : Profile} (h : Tabled p) (e : ¬ Three p) : 2 ≤ lastPrime p ∧ lastPrime p < 2 ^ 31 := by
  unfold lastPrime; rcases h.two e with ⟨-, -, a | a⟩ | ⟨-, -, a⟩ <;> rw [a] <;> decide

variable (R : Rich)
include R
theorem shift (κ d : Bytes) (i : ℕ) : (shiftOf κ d i).isSome := by
  simp only [shiftOf]
  rw [dif_pos (R [] _ _).2.2]; rfl

/-! ## Commit -/
theorem part (sh layer g x a seed b v h) : (partTerms sh (commitTape sh layer g) x a seed b v h).isSome :=
  foldlM_some fun _ _ _ => map_some (foldlM_some fun _ _ _ => map_some (manyQ (R _ _ _).1 _ _))
theorem commit (sh layer g fresh nonces) : (commitMessage sh layer g fresh nonces).isSome :=
  map_some (foldlM_some fun _ _ _ => map_some (bind_some (part R ..) fun _ _ => map_some (part R ..)))
theorem cover {p : Profile} (h : Tabled p) (e : ¬ Three p) (nm g t x label) : (firstCover p nm g t x label).isSome :=
  map_some (manyM (R [] _ _).2 (last h e).1 (last h e).2 _ _)
theorem message (x : Garbling) (h : Tabled x.p) (e : ¬ Three x.p) : x.message.isSome := by
  refine map_some (mapM_some fun a _ => ?_)
  unfold Garbling.sent
  split_ifs
  · refine map_some (bind_some' (map_some (manyM (by cases Option.bind _ _ <;> exact (R [] _ _).2) (last h e).1 (last h e).2 _ _))
      fun _ => bind_some' (mapM_some fun t _ => ?_) fun _ => rfl)
    exact bind_some' (mapM_some fun _ _ => cover R h e ..) fun _ => rfl
  all_goals rfl
theorem committed (aes) (s : list.Signer) (h : Tabled s.share.group.profile) (made fresh) : (Holder.committed aes s made fresh).isSome := by
  refine bind_some (commit R ..) fun _ _ => ?_
  split_ifs with e
  · rfl
  · exact map_some (message R _ h e)

/-! ## A holder -/
theorem pads (o : Opened) (s use i) : ∀ t ∈ o.pads s use i, RichTape t.1 := fun t ht => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  exact (R _ _ _).1
omit R in
theorem inTurn {α : Type} {f : Opened → α → Try (Opened × Bytes)} (h : ∀ o x, There (f o x)) (o : Opened) (l : List α) : There (o.inTurn f l) :=
  there_foldlM (fun _ _ => there_bind (h ..) fun _ => there_pure _) ..
theorem release (aes s m) (o : Opened) (told) : There (o.release aes s m told) := by
  refine there_bind (there_must ..) fun l => ?_
  cases l with
  | nil => exact there_pure _
  | cons w l =>
    refine there_bind (there_bind (there_drawn (map_some (mapM_some fun t ht => map_some (manyP (pads R o s _ _ t ht) ..)))) fun _ => there_pure _)
      fun _ => there_bind (inTurn (fun _ _ => there_bind (there_must ..) fun _ => there_pure _) ..) fun _ => there_pure _
theorem masks (s) (o : Opened) (i c) : (o.masks s i c).isSome :=
  map_some (mapM_some fun _ _ => map_some (map_some (mapM_some fun t ht => map_some ((pads R o s _ _ t ht).1 0).2.1)))
theorem bodyTwo (s m) (o : Opened) : There (o.bodyTwo s m) :=
  there_bind (there_must ..) fun _ => there_bind (there_drawn (bind_some'
    (mapM_some fun t ht => map_some (manyM (pads R o s _ _ t ht) (whole _).1 (whole _).2 ..)) fun _ => rfl)) fun _ => there_pure _
theorem pickAt (s m) (o : Opened) (i) : There (o.pickAt s m i) :=
  there_bind (there_must ..) fun _ => there_bind (there_drawn (shift R ..)) fun _ => there_bind (there_must ..) fun _ =>
    there_bind (there_must ..) fun _ => there_pure _
theorem step (aes s m) (o : Opened) (c reply) : There (o.step aes s m c reply) := by
  have three : ∀ (o' : Opened) told (k : Opened × Bytes → Bytes → Bytes × Opened × Store), There (do
      let b ← o'.release aes s m told
      let x ← drawn (o'.masks s o.picks.length c)
      pure (k b x)) := fun o' told k => there_bind (release R ..) fun _ => there_bind (there_drawn (masks R ..)) fun _ => there_pure _
  have two : ∀ (o' : Opened) (k : Opened × Bytes → Bytes × Opened × Store), There (do
      let b ← o'.inTurn (fun o _ => o.bodyTwo s m) (List.range c)
      pure (k b)) := fun o' k => there_bind (inTurn (fun _ _ => bodyTwo R ..) ..) fun _ => there_pure _
  unfold Opened.step
  dsimp only
  split
  · rfl
  · split <;> refine there_bind (by first | exact there_pure _ | exact there_must ..) fun told =>
      there_bind (inTurn (pickAt R s m) ..) fun a => ?_
    all_goals
      split
      · exact three ..
      · exact two ..
theorem sign (aes s) (m : Holder.Memory) (A b w) : (m.sign aes s A b w).isSome := by
  unfold Holder.Memory.sign
  split
  · rfl
  · rfl
  · split_ifs
    · unfold Holder.Memory.advance
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact map_some (step R ..)
    · rfl
    · rfl
    · split <;> rfl

/-! ## The coordinator -/
open Desk
theorem openKeys_some (g : key.Group) (h : Tabled g.profile) (e : ¬ Three g.profile) (x L terms) : (openKeys g x L terms).isSome := by
  simp only [openKeys]
  cases sumTerms g.profile terms with
  | none => rfl
  | some s => exact bind_some' (mapM_some fun _ _ => bind_some' (mapM_some fun _ _ => cover R h e ..) fun _ => rfl) fun _ => rfl
/-- In three rounds no tables are kept. -/
def Plain (g : key.Group) (b : Board) : Prop := Three g.profile → ∀ s ∈ b.batches, ∀ h, some h ∈ s.attempts → h.tables = none
theorem keys (g : key.Group) (h : Tabled g.profile) (b : Board) (hb : Plain g b) (S x y terms) {k} (hk : b.kept y = some k) :
    (Board.keysOf g S x k terms).isSome := by
  unfold Board.keysOf
  split
  · rfl
  · rename_i L hL
    refine map_some (openKeys_some R g h (fun e => ?_) ..)
    obtain ⟨s, hs, hk⟩ := Option.bind_eq_some_iff.1 hk
    have := hb e s (List.mem_of_find?_eq_some hs) k (List.mem_of_getElem? (by simpa [Option.join_eq_some_iff] using hk))
    rw [this] at hL; cases hL
theorem opens (g : key.Group) (h : Tabled g.profile) (b : Board) (hb : Plain g b) (S μ f bodies) :
    ∃ x, b.opens g S μ f bodies = some x ∧ x.2.batches = b.batches := by
  simp only [Board.opens]
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i k hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keys R g h b hb S f.positions[f.opened]!.1 _
      (cutAt (List.zipWith (wrapped f.d f.opened) f.chains bodies) 0 (termsBytes g.profile)) hk)
    rw [hy]
    refine ⟨_, rfl, ?_⟩
    cases y with
    | none => rfl
    | some keys => dsimp only; split <;> rfl
theorem opensAll (g : key.Group) (h : Tabled g.profile) (S μ answers) :
    ∀ n i f (b : Board), Plain g b → (Board.opensAll g S μ answers n i f b).isSome
  | 0, _, _, _, _ => rfl
  | n + 1, i, f, b, hb => by
    obtain ⟨x, e, hx⟩ := opens R g h b hb S μ f (cutAt answers i (bodyBytes g.profile))
    rw [Board.opensAll, e, Option.bind_some]
    split
    · exact opensAll g h S μ answers n _ _ _ fun e => hx ▸ hb e
    · rfl
theorem opensHead (g : key.Group) (h : Tabled g.profile) (b : Board) (hb : Plain g b) (S f bodies) :
    ∃ x, b.opensHead g S f bodies = some x ∧ x.2.batches = b.batches := by
  simp only [Board.opensHead]
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i k hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keys R g h b hb S f.positions[f.opened]!.1 _
      (cutAt (List.zipWith (wrapped f.d f.opened) f.chains bodies) 0 (termsBytes g.profile)) hk)
    rw [hy]
    refine ⟨_, rfl, ?_⟩
    cases y with
    | none => rfl
    | some keys => dsimp only; split <;> rfl
theorem opensHeads (g : key.Group) (h : Tabled g.profile) (S answers) :
    ∀ n i f (b : Board), Plain g b → (Board.opensHeads g S answers n i f b).isSome
  | 0, _, _, _, _ => rfl
  | n + 1, i, f, b, hb => by
    obtain ⟨x, e, hx⟩ := opensHead R g h b hb S f (cutAt answers i (headBytes g.profile))
    rw [Board.opensHeads, e, Option.bind_some]
    split
    · exact opensHeads g h S answers n _ _ _ fun e => hx ▸ hb e
    · rfl
theorem steps (g : key.Group) (b : Board) (S μ f reply) : (b.steps g S μ f reply).isSome := by
  refine bind_some' (mapM_some fun i _ => ?_) fun _ => ?_
  · unfold Board.pickAt
    cases Board.kept _ _ with
    | none => rfl
    | some k => exact map_some (shift R ..)
  · dsimp only; split_ifs <;> rfl
theorem round (g : key.Group) (h : Tabled g.profile) (b : Board) (answers) (fit : FitBoard g.profile b) : (b.round g answers).isSome := by
  have hb : Plain g b := fun e s hs k hk => by simpa [e] using (fit.batches s hs).2 k hk
  unfold Board.round
  split
  · split
    · unfold Board.roundCut
      split
      · rfl
      split
      swap
      · rfl
      refine bind_some ?_ fun x _ => by split <;> first | rfl | exact steps R ..
      simp only [Board.readsHeads]
      split
      · rfl
      · exact map_some (opensHeads R g h _ _ _ _ _ _ hb)
    refine bind_some ?_ fun x _ => ?_
    · simp only [Board.reads]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact map_some (opensAll R g h _ _ _ _ _ _ _ hb)
    · split
      · rfl
      · exact steps R ..
      · rfl
      · rfl
  · rfl
end Rich

theorem ends_holds : Ends := ⟨Rich.zero_rich, fun R aes s g => ⟨fun h => Rich.committed R aes s h.toTabled, Rich.sign R aes s,
  fun h b answers => Rich.round R g h.toTabled b answers⟩⟩

end Refine.Frazil
