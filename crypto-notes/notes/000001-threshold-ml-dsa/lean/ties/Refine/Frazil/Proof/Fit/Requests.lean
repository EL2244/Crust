import Refine.Frazil.Proof.Fit.Entries
import Refine.Frazil.Proof.Profile
import Refine.Frazil.Proof.Keys.Base
import Refine.SeedEngine.Proof.Name
/-! # Requests and commitments -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf Holder Desk
open frazil.profile (Profile)
open frazil.stock (Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

theorem padded_length (pads : List (Tape × Bool)) (terms : List K) : (paddedK pads terms).length = 32 * terms.length := by
  simp [paddedK, kBytes, List.length_flatMap, Function.comp_def, Nat.mul_comm]
theorem members_zero : members 0 = ∅ := by simp [members]
theorem order_reads {p : Profile} (h : Tabled p) {o} (a : Frazil.Admits p o) : orderOf p (orderBytes o) = .ok o := by
  have e : ∃ o', Frazil.Admits p o' ∧ orderBytes o' = orderBytes o := ⟨o, a, rfl⟩
  unfold orderOf
  rw [if_neg, dif_pos e, Proof.orderBytes_inj h e.choose_spec.1 a e.choose_spec.2]
  cases c : o.short <;> simp [orderBytes, le_one', le, List.range_succ, c]

theorem asked_body {g : key.Group} (h : Tabled g.profile) {o body} (e : bodyOf g.profile (orderBytes o) = .ok body) :
    asked (unnamed g).profile body = .ok (g.profile, orderBytes o) ∧ body.length ≤ 12 := by
  have l : (orderBytes o).length = 8 := by simp [orderBytes]
  unfold bodyOf at e
  unfold unnamed
  split at e
  · cases e; rw [if_neg ‹_›]; exact ⟨(Proof.asked_plain ‹_› _).1, by omega⟩
  rename_i nm
  rw [not_not] at nm
  split at e <;> cases e
  have q := ((h.guards nm.guarded).2.2 nm).2.resolve_left ‹_›
  obtain ⟨S, eS⟩ := id nm
  have v : namedSet g.profile = S.val := by rw [namedSet, eS]
  have n : number ((orderBytes o ++ le 4 (namedSet g.profile)).drop 8) = S.val := by
    rw [List.drop_left' l, number_le, v, Nat.mod_eq_of_lt (by have := S.hBounds; simpa using this)]
  refine ⟨?_, by simp [l]⟩
  unfold asked
  rw [if_pos nm]
  simp only [n]
  rw [if_neg (not_not.2 ⟨_, rfl⟩), if_neg (by simp [l]), if_pos (by exact v ▸ q), List.take_left' l,
    show (⟨.ofNat _ S.val⟩ : U32) = S from congrArg UScalar.mk (BitVec.ofNat_toNat ..), ← eS]

theorem requests_holds : Requests := by
  intro g o r h1 h2 h3 h4 h5 b
  have e : b = requestBytes r := by simp only [b, requestOn, requestBytes, h1, h2, h3, h4, bytes_length]
  refine ⟨e, by rw [e, batchName, rid, nameInput], fun P s f tb hg named hs hw hn k1 k2 a l1 l2 => ?_⟩
  obtain ⟨ak, hl⟩ := asked_body tb h5
  rw [← hg] at ak
  rw [bytes_length] at hl
  have same : P.signer.share.group.setup = g.setup ∧ P.signer.share.group.profile.n = g.profile.n := by
    rw [hg, unnamed]; split <;> exact ⟨rfl, rfl⟩
  rw [everyone, ← same.2, ← everyone] at h3
  rw [← same.1] at h2 k2
  rw [← same.2] at l1
  have row := f.signer.share.group.row
  have sz := row.sizes
  have me := f.signer.share.me
  obtain ⟨⟨sn, sf, -⟩, -, nm, km, -⟩ := f.signer.keys.2
  have tg : targets r = Finset.range P.signer.share.group.profile.n.val := by
    rw [targets, h3, h4, members_zero, Finset.union_empty, ← Proof.rising_toFinset, Proof.rising_everyone (by omega), List.toFinset_range]
  have pr : members r.preparers.val = Finset.range P.signer.share.group.profile.n.val := by
    rw [← tg, targets, h4, members_zero, Finset.union_empty]
  have fm : Formed r := ⟨by omega, by rw [tg, l1, Finset.card_range]⟩
  have ex : ∃ r', Formed r' ∧ requestBytes r' = b := ⟨r, fm, e.symm⟩
  have ch : ex.choose = r :=
    (SeedEngine.Proof.requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 fm (by rw [ex.choose_spec.2, e])).1
  have ad : SeedEngine.Admits r P.signer.keys s := by
    refine ⟨⟨h1.trans k1.symm, h2.trans k2.symm, h2.trans nm.symm, by simp [h4, members_zero], fun j hj => ?_, ?_, ?_, fm.2⟩, ?_⟩
    · rw [sn]; simpa [tg] using hj
    · rw [tg, km]; simpa using me
    · rw [pr, sf, Finset.card_range]; omega
    · rw [← l2, place, tg, km, show (Finset.range P.signer.share.group.profile.n.val).filter (· < P.signer.share.me.val) =
        Finset.range P.signer.share.me.val by ext; simp; omega, Finset.card_range]
  unfold admitted
  simp only [hs, hw, orElse, dif_pos ex, ch, Bind.bind, Except.bind, need, ad, ak, order_reads tb a, named, h3, h4, hn, Option.isNone_none, and_self, if_true]
  rfl

theorem mapM_at {α β : Type} {f : α → Except Abort β} {l : List α} {r : List β} (e : l.mapM f = .ok r) :
    ∀ (i : ℕ) a, l[i]? = some a → ∃ y, r[i]? = some y ∧ f a = .ok y := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.mapM_cons, then_ok] at e
    obtain ⟨y, e1, e⟩ := e
    obtain ⟨ys, e2, e⟩ := then_ok.1 e
    cases e
    rintro (_ | i) a h
    · obtain rfl := Option.some.inj h; exact ⟨y, rfl, e1⟩
    · exact ih e2 i a h
theorem flat_at {α β : Type} (f : α → List β) (n : ℕ) : ∀ (l : List α), (∀ x ∈ l, (f x).length = n) →
    (l.flatMap f).length = n * l.length ∧ ∀ (i : ℕ) x, l[i]? = some x → ∀ r, ((l.flatMap f ++ r).drop (n * i)).take n = f x
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := flat_at f n l fun x hx => h x (.tail _ hx)
    have ha := h a (.head _)
    refine ⟨by simp only [List.flatMap_cons, List.length_append, h1, ha, List.length_cons]; ring, ?_⟩
    rintro (_ | i) x e r
    · obtain rfl := Option.some.inj e
      simp only [List.flatMap_cons, List.append_assoc, Nat.mul_zero, List.drop_zero]
      exact List.take_left' ha
    · rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      exact h2 i x e r
theorem shown_length (w : _root_.Moulin.Digits) : (shownBytes w).length = 2688 := by
  rw [shownBytes, Proof.Keys.pack_length, List.length_ofFn]

theorem commitments_holds : Commitments := by
  intro g b γ o parts out b' e hγ nw
  unfold Board.add at e
  dsimp only at e
  split at e
  swap
  · cases e
  obtain ⟨all, e1, e⟩ := then_ok.1 e
  cases e
  have l8 : (γ.take 8).length = 8 := by simp [hγ]
  have la : all.length = o.attempts.val := by simpa using (mapM_ok e1).1
  obtain ⟨f1, f2⟩ := flat_at (fun x : Desk.Held => shownBytes x.w) 2688 all fun x _ => shown_length _
  refine ⟨List.take_left' l8, by rw [List.length_append, l8, f1, la], fun h h' hd t a ha x hx hm => ?_⟩
  obtain ⟨k, k1, k2⟩ := mapM_at e1 a a (by simp [ha])
  have t2 := t.2.2 a _ hx
  rw [List.drop_left' l8, show (some x).filter (·.mark = .Sent) = some x by simp [hm]] at t2
  have w := f2 a k k1 []
  rw [List.append_nil] at w
  obtain ⟨y, y1, y2, y3, y4⟩ := t2
  rw [w] at y3 y4
  refine ⟨y, y1, by rw [y2], k, ?_, ?_, ?_⟩
  · show (List.find? _ (b.batches ++ [_])).bind _ = _
    rw [List.find?_append, List.find?_eq_none.2 fun s hs => by simpa using nw s hs]
    simp [k1]
  · rw [IsDigits, y3, shownBytes]
    have := Proof.Keys.split_pack (w := 14) (l := List.ofFn fun i => (k.w i).val) (by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact ZMod.val_lt _)
    rwa [List.length_ofFn] at this
  · rw [y4, hd]
    unfold keptAt at k2
    obtain ⟨z, -, k2⟩ := then_ok.1 k2
    split at k2 <;> obtain ⟨u, -, k2⟩ := then_ok.1 k2 <;> cases k2 <;> rfl

end Refine.Frazil.Fit
