import Refine.Frazil.Proof.Fit.Entries
import Refine.Frazil.Proof.Profile.Facts
/-! # The end of a list at both sides -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf Holder Desk
open frazil.profile (Profile)
open frazil.stock (Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

/-- No batch holds the attempt. -/
def Gone (b : Board) (y : Ident) : Prop := ∀ s ∈ b.batches, s.digest = y.1 → s.attempts[y.2]?.join = none
theorem Gone.kept {b y} (h : Gone b y) : b.kept y = none := by
  unfold Board.kept
  generalize e : List.find? _ b.batches = z
  rcases z with _ | s
  · rfl
  · exact h s (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
/-- b' has the free items of b, owes more, and keeps less. -/
structure Less (b b' : Board) : Prop where
  free : b'.attempts = b.attempts ∧ b'.kits = b.kits
  owed : ∀ j : ℕ, j < b.owed.length → j < b'.owed.length ∧ b.owed[j]! <+: b'.owed[j]!
  apart : (b'.batches.map (·.digest)).Nodup
  gone : ∀ y, Gone b y → Gone b' y
theorem Less.refl {b : Board} (a : (b.batches.map (·.digest)).Nodup) : Less b b := ⟨⟨rfl, rfl⟩, fun _ h => ⟨h, List.prefix_rfl⟩, a, fun _ h => h⟩
theorem Less.trans {a b c : Board} (x : Less a b) (y : Less b c) : Less a c :=
  ⟨⟨y.free.1.trans x.free.1, y.free.2.trans x.free.2⟩,
    fun j h => ⟨(y.owed j (x.owed j h).1).1, (x.owed j h).2.trans (y.owed j (x.owed j h).1).2⟩, y.apart, fun z e => y.gone z (x.gone z e)⟩
theorem spend_less (b : Board) (a : (b.batches.map (·.digest)).Nodup) (kind : ℕ) (x : Ident) :
    Less b (b.spend kind x) ∧ (kind = 0 → Gone (b.spend kind x) x) := by
  unfold Board.spend
  dsimp only
  generalize ei : List.findIdx _ b.batches = i
  rcases e : b.batches[i]? with _ | s
  · refine ⟨.refl a, fun _ s hs d => absurd ?_ (not_lt.2 (List.getElem?_eq_none_iff.1 e))⟩
    exact ei ▸ List.findIdx_lt_length_of_exists ⟨s, hs, by simpa using d⟩
  obtain ⟨hi, es⟩ := List.getElem?_eq_some_iff.1 e
  have d : s.digest = x.1 := by subst ei; simpa [es] using List.findIdx_getElem (w := hi)
  clear ei
  have other : ∀ n (hn : n < b.batches.length), n ≠ i → b.batches[n].digest ≠ x.1 := fun n hn ne c =>
    ne ((List.Nodup.getElem_inj_iff a (hi := by simpa using hn) (hj := by simpa using hi)).1 (by simp [c, es, d]))
  simp only [Option.elim]
  split
  · refine ⟨⟨⟨rfl, rfl⟩, fun j h => ⟨by simpa [Board.oweAll] using h, by simp [Board.oweAll, h]⟩,
      a.sublist ((List.eraseIdx_sublist ..).map _), fun y h z hz => h z (List.mem_of_mem_eraseIdx hz)⟩, fun _ z hz c => ?_⟩
    obtain ⟨n, hn, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hz
    exact absurd c (other n hn ne)
  · refine ⟨⟨⟨rfl, rfl⟩, fun j h => ⟨h, List.prefix_rfl⟩, ?_, fun y h z hz c => ?_⟩, fun k z hz c => ?_⟩
    · have : (b.batches.map (·.digest)).set i s.digest = b.batches.map (·.digest) := List.ext_getElem (by simp) fun n _ _ => by
        by_cases c : i = n
        · subst c; simp [es]
        · simp [c]
      show ((b.batches.set i _).map _).Nodup
      rwa [List.map_set, this]
    · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact h z hz c
      · have := h s (es ▸ List.getElem_mem hi) c
        dsimp only
        split
        · rw [List.getElem?_set]
          split
          · split <;> rfl
          · exact this
        · exact this
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
      by_cases u : i = n
      · subst u; simp only [k, List.getElem_set_self, if_true, List.getElem?_set]; split <;> rfl
      · rw [List.getElem_set_ne u] at c
        exact absurd c (other n (by simpa using hn) (Ne.symm u))
theorem ends_less (g : key.Group) (b : Board) (a : (b.batches.map (·.digest)).Nodup) (f : Live) (k : ℕ) :
    Less { b with attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
                  kits := (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else []) ++ b.kits }
      (b.ends g f k) ∧ ∀ x ∈ f.positions.zipIdx, x.2 < k → Gone (b.ends g f k) x.1.1 := by
  unfold Board.ends
  dsimp only
  generalize max k (f.named + f.asked) = n
  suffices h : ∀ (L : List ((Ident × Ident) × ℕ)) (c : Board), (c.batches.map (·.digest)).Nodup →
      let c' := L.foldl (init := c) fun b x =>
        let b := if x.2 < k then b.spend 0 x.1.1 else b
        if Three g.profile ∧ x.2 < n then b.spend 1 x.1.2 else b
      Less c c' ∧ ∀ x ∈ L, x.2 < k → Gone c' x.1.1 by
    obtain ⟨u, v⟩ := h f.positions.zipIdx.reverse { b with
      attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
      kits := (if Three g.profile then (f.positions.drop n).map Prod.snd else []) ++ b.kits } a
    have w := (spend_less _ u.apart 2 f.coin).1
    exact ⟨u.trans w, fun x hx hk => w.gone _ (v x (List.mem_reverse.2 hx) hk)⟩
  intro L
  induction L with
  | nil => exact fun c h => ⟨.refl h, nofun⟩
  | cons y L ih =>
    intro c h
    have one : Less c (if y.2 < k then c.spend 0 y.1.1 else c) ∧ (y.2 < k → Gone (if y.2 < k then c.spend 0 y.1.1 else c) y.1.1) := by
      split
      · exact ⟨(spend_less c h 0 _).1, fun _ => (spend_less c h 0 _).2 rfl⟩
      · exact ⟨.refl h, fun d => absurd d ‹_›⟩
    have two (c : Board) (h : (c.batches.map (·.digest)).Nodup) : Less c (if Three g.profile ∧ y.2 < n then c.spend 1 y.1.2 else c) := by
      split
      exacts [(spend_less c h 1 _).1, .refl h]
    have t := two _ one.1.apart
    obtain ⟨u, v⟩ := ih _ t.apart
    refine ⟨(one.1.trans t).trans u, fun x hx hk => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [u.gone _ (t.gone _ (one.2 hk)), v x hx hk]
theorem owe_at (e : ℕ → Bytes) : ∀ (L : List (ℕ × ℕ)) (o : List Bytes) (j : ℕ), j < o.length → (L.map (·.1)).Nodup →
    let o' := L.foldl (fun o x => o.modify x.1 (· ++ e x.2)) o
    j < o'.length ∧ (j ∉ L.map (·.1) → o'[j]! = o[j]!) ∧ ∀ r, (j, r) ∈ L → o'[j]! = o[j]! ++ e r
  | [], _, _, h, _ => ⟨h, fun _ => rfl, nofun⟩
  | x :: L, o, j, h, n => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    obtain ⟨a, b, c⟩ := owe_at e L (o.modify x.1 (· ++ e x.2)) j (by simpa using h) n2
    refine ⟨a, fun d => ?_, fun r d => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at d
      exact (b d.2).trans (by simp [h, Ne.symm d.1])
    · rcases List.mem_cons.1 d with rfl | d
      · exact (b n1).trans (by simp [h])
      · have : x.1 ≠ j := fun u => n1 (List.mem_map.2 ⟨_, d, u.symm⟩)
        exact (c r d).trans (by simp [h, this])
theorem mem_drop {α β : Type} (f : α → β) {l : List α} (n : (l.map f).Nodup) {x} (hx : x ∈ l.zipIdx) (k : ℕ) : f x.1 ∈ (l.drop k).map f ↔ k ≤ x.2 := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
  refine ⟨fun h => ?_, fun h => List.mem_map_of_mem (List.mem_iff_getElem?.2 ⟨x.2 - k, by simp [Nat.add_sub_cancel' h, hi, e]⟩)⟩
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 h
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy
  have : k + i = x.2 := (List.Nodup.getElem_inj_iff n (hi := by simp at hi' ⊢; omega) (hj := by simpa using hi)).1 (by simpa [e] using ey)
  omega

theorem ends_holds : Ends := by
  intro g b f S μ keys r j m i o ho p ht hr hj fm am ab wc fi ps out
  have ho : m.lists[i]? = some o := ho
  have ow : Owned p ⟨m.store, o :: m.lists.eraseIdx i⟩ := fm.owned.perm (perm_at ho)
  have fl := fm.lists.2 o (List.mem_of_getElem? ho)
  have owes (e : ℕ → Bytes) (k : ℕ) : b.owed[j]! ++ e r <+: ((b.oweSigners e).ends g f k).owed[j]! := by
    obtain ⟨u, -⟩ := ends_less g (b.oweSigners e) ab f k
    obtain ⟨o1, -, o2⟩ := owe_at e (rising S).zipIdx b.owed j hj (by rw [List.zipIdx_map_fst]; exact Proof.rising_nodup S)
    have := (u.owed j (by simpa [Board.oweSigners, ht] using o1)).2
    rw [← o2 r (List.mem_zipIdx_iff_getElem?.2 hr)]
    simpa only [Board.oweSigners, ht, Option.elim] using this
  have main (owed : List Bytes) (k keep : ℕ) (hk : ∀ n < f.positions.length, n < k ↔ n < keep)
      (hm : ∀ n < f.positions.length, n < max keep o.picks.length ↔ n < max k (f.named + f.asked)) :
      Agree p f (Board.ends g { b with owed } f k) (m.close p i keep) := by
    obtain ⟨u, v⟩ := ends_less g { b with owed } ab f k
    intro x hx
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
      have hz : (x, n) ∈ f.positions.zipIdx := List.mem_zipIdx_iff_getElem?.2 hn
      have hl := (mem_zip hz).2
      have al : Apart (left p keep m.store o) := (left_fol ow keep (c := True) fun _ _ _ => trivial).apart am
      have nm := ow.names o (.head _) x (ps ▸ hx)
      have ec : (m.close p i keep).store = (left p keep m.store o).sweep := by rw [Memory.close, ho]; rfl
      have sa := (attemptMark_sweep_eq al nm.1).trans (left_attempt_in ow keep (x := (x, n)) (ps ▸ hz))
      rw [u.free.1, u.free.2, ec]
      refine ⟨?_, fun t => ?_⟩
      · simp only [List.mem_append, mem_drop Prod.fst (ps ▸ ow.first.1) hz k, (out x hx).1, or_false]
        have := hk n hl
        split
        · rw [sa, if_neg (by simp only []; omega)]
        · rw [if_pos (by simp only []; omega)] at sa
          exact ⟨Option.map_eq_none_iff.1 sa, (v _ hz (by simp only []; omega)).kept⟩
      · rw [(kitMark_sweep_eq al nm.2).trans (left_kit_in ow keep t (x := (x, n)) (ps ▸ hz))]
        simp only [if_pos (show Three g.profile from t), List.mem_append, mem_drop Prod.snd (ps ▸ (ow.second t).1) hz, (out x hx).2,
          or_false]
        have := hm n hl
        by_cases u : n < max keep o.picks.length
        · rw [if_pos u, if_neg (show ¬ max k (f.named + f.asked) ≤ n by omega)]
        · rw [if_neg u, if_pos (show max k (f.named + f.asked) ≤ n by omega)]
  have len : f.positions.length ≤ 16 := ps ▸ fl.picks.2.1
  refine ⟨fun hd => ?_, fun pk h0 hk ac => ?_⟩
  · intro e
    have := (entries_holds p m f.coin [] wc).2.1
    simp only [List.append_nil, fi, Option.elim] at this
    rw [this, Board.close, if_pos hd]
    exact ⟨owes (fun _ => entry 3 f.coin []) _, main _ f.positions.length 16 (fun n hn => by omega) fun n hn => by omega⟩
  · intro e
    have lt : f.opened - 1 < 256 := by
      obtain ⟨a, ha, -⟩ := ac
      have := (List.getElem?_eq_some_iff.1 ha).1
      have h1 := fl.accept
      have h2 := fl.picks
      split at h1 <;> omega
    have := ((entries_holds p m f.coin [] wc).2.2 i fi o ho _ lt).1 _ hk
    simp only [List.append_nil, if_pos ac] at this
    rw [this]
    exact ⟨owes (fun i => entry 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)) _, main _ f.opened _ (fun n hn => by omega) fun n hn => by omega,
      main b.owed f.opened _ (fun n hn => .rfl) fun n hn => by omega⟩

end Refine.Frazil.Fit
