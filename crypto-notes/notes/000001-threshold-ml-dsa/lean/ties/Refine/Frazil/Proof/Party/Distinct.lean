import Refine.Frazil.Proof.Party.Withheld
/-! # Open lists have distinct coins -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Proof.Lists Shelf
variable {p : profile.Profile} {m : Memory}
theorem close_sl (i k) : (m.close p i k).lists.Sublist m.lists := by
  unfold Memory.close
  cases m.lists[i]?
  exacts [.refl _, List.eraseIdx_sublist ..]
theorem entry_sl (b) : (m.entry p b).2.lists.Sublist m.lists := by
  unfold Memory.entry
  dsimp only
  generalize (if byteAt b 0 = 2 then 12 + keyBytes p else if byteAt b 0 = 4 then 12 else 11) = len
  generalize (if byteAt b 0 = 2 then (.error .Test : Except Abort ℕ) else .ok len) = bad
  split
  · exact .refl _
  split
  · exact List.filter_sublist
  cases m.find _
  · exact .refl _
  · simp only [Option.elim]; split <;> exact close_sl _ _
theorem settle_sl : ∀ (n) (m : Memory) (b), (m.settle p n b).2.lists.Sublist m.lists
  | 0, _, _ => .refl _
  | n + 1, m, b => by
    have := entry_sl (p := p) (m := m) b
    unfold Memory.settle
    split
    · exact .refl _
    split <;> rename_i e <;> rw [e] at this
    exacts [(settle_sl n _ _).trans this, this]
theorem closeNamed_sl (b) : (m.closeNamed p b).lists.Sublist m.lists := by
  unfold Memory.closeNamed
  dsimp only
  split
  · cases m.find _
    exacts [.refl _, close_sl _ _]
  · exact .refl _
theorem set_coin {l : List Opened} {i o o'} (ho : l[i]? = some o) (e : o'.coin = o.coin) : (l.set i o').map (·.coin) = l.map (·.coin) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ho
  rw [List.map_set, e, ← List.getElem_map (·.coin : Opened → Ident) (h := by simpa using hi), List.set_getElem_self]
theorem sign_coins {aes s A b w} (f : FitMemory s.share.group.profile s.share.me.val m) : ∀ x ∈ m.sign aes s A b w,
    (x.2.lists.map (·.coin)).Sublist ((m.settle s.share.group.profile 1024 b).2.lists.map (·.coin)) ∨
    ∃ A' b' i y, (m.settle s.share.group.profile 1024 b).2.start aes s A' b' w i = .ok y ∧ x.2 = y.2 := by
  intro x e
  have g := (settle_fit f 1024 b).1
  obtain e | ⟨c, e⟩ | ⟨c, rfl⟩ | ⟨A, -, c, i, y, ey, e⟩ | ⟨c, e⟩ := sign_cases x e
  · rw [e]; exact .inl (.refl _)
  · obtain ⟨-, _, rfl⟩ | ⟨i, -, o, ho, ⟨-, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨y, ey, n, t, rfl⟩⟩ := advance_cases x e
    · exact .inl (.refl _)
    · exact .inl (.refl _)
    · exact .inl ((close_sl _ _).map _)
    · exact .inl (by rw [set_coin ho (keeps_holds aes s _ o _ _ y (g.lists.2 o (List.mem_of_getElem? ho)) ey).1])
  · obtain ⟨-, _, e⟩ | ⟨i, -, o, -, ⟨_, e⟩ | ⟨-, -, -, e⟩⟩ := rest_cases (m := (m.settle s.share.group.profile 1024 b).2) s c <;> rw [e]
    exacts [.inl (.refl _), .inl ((close_sl _ _).map _), .inl ((close_sl _ _).map _)]
  · exact .inr ⟨A, c, i, y, ey, e⟩
  · rw [e]; exact .inl ((closeNamed_sl _).map _)
def Coins (seen : List Bytes) (m : Memory) : Prop := (m.lists.map (·.coin)).Nodup ∧ ∀ x ∈ m.lists.map (·.coin), x.1 ∈ seen ∧ x.1.length = 64 ∧ ¬ m.store.FreeCoin x
theorem apart_step {aes s seen g m'} (f : FitMemory s.share.group.profile s.share.me.val m) (k : Known seen m) (I : Coins seen m) (c : Call aes s m g m')
    (n : ∀ x ∈ g, x ∉ seen) : Coins (seen ++ g.toList) m' := by
  have sub {g m'} (c : Call aes s m g m') (n : ∀ x ∈ g, x ∉ seen) (h : (m'.lists.map (·.coin)).Sublist (m.lists.map (·.coin))) : Coins (seen ++ g.toList) m' :=
    ⟨I.1.sublist h, fun x hx => have ⟨a, b, z⟩ := I.2 x (h.subset hx); ⟨List.mem_append_left _ a, b, fun y => z (((call_final f k c n).2 x a b).2.2.1 y)⟩⟩
  have both {A b w x} (e : x ∈ m.sign aes s A b w) (c : Call aes s m none x.2) : Coins (seen ++ (none : Option Bytes).toList) x.2 := by
    obtain h | ⟨A', b', i, y, ey, r⟩ := sign_coins f x e
    · exact sub c nofun (h.trans ((settle_sl _ _ _).map _))
    have I₁ := sub (.salt b) nofun ((settle_sl _ _ _).map _)
    have k₁ := (call_final (aes := aes) f k (.salt b) nofun).1
    obtain ⟨coin, L, o, -, len, -, fr, -, rfl, -, -, ex⟩ := start_ok ey
    have el : x.2.lists = (m.settle s.share.group.profile 1024 b).2.lists ++ [o] := by rw [r, ex]
    have gone := ((spends_holds aes s _ (settle_fit f 1024 b).1 k₁.1).2.1 A' b' w i y ey o (by simp [ex])).2
    rw [Coins, el, List.map_append]
    refine ⟨List.nodup_append.2 ⟨I₁.1, by simp, fun u hu v hv z => ?_⟩, fun u hu => ?_⟩
    · obtain rfl : v = o.coin := by simpa using hv
      exact (I₁.2 u hu).2.2 (z ▸ fr)
    · rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨a, b, z⟩ := I.2 u (((settle_sl _ _ _).map _).subset hu)
        exact ⟨List.mem_append_left _ a, b, fun y => z (((call_final f k c nofun).2 u a b).2.2.1 y)⟩
      · obtain rfl : u = o.coin := by simpa using hu
        obtain ⟨h, hh, -⟩ := fr
        have := held_prefix hh
        have e : o.coin.1 = bytes h.digest.val := this.1.eq_of_length (by simp [len])
        exact ⟨e ▸ k₁.2 h this.2, len, r ▸ gone⟩
  cases c with
  | salt b => exact sub (.salt b) n ((settle_sl _ _ _).map _)
  | sign A b x e => exact both e (.sign A b x e)
  | announce A b x e => exact both e (.announce A b x e)
  | approve A d =>
    refine sub (.approve A d) n ?_
    obtain e | ⟨-, i, o, ho, -, e⟩ := approve_eq (m := m) s A d <;> rw [e]
    exact (set_coin (o' := { o with waits := false }) ho rfl) ▸ .refl _
  | decline d =>
    refine sub (.decline d) n ?_
    obtain e | ⟨i, e⟩ := decline_eq (p := s.share.group.profile) (m := m) d <;> rw [e]
    exact (close_sl _ _).map _
  | withdraw => exact sub .withdraw n (List.filter_sublist.map _)
  | discard => exact sub .discard n (List.nil_sublist _)
  | take i h b h' e t => exact sub (.take i h b h' e t) n (.refl _)
  | verdict h c => exact sub (.verdict h c) n (.refl _)
theorem distinct_holds : Distinct := by
  intro aes s seen m c
  suffices h : FitMemory s.share.group.profile s.share.me.val m ∧ Known seen m ∧ Coins seen m from
    .of_map Prod.fst (by simpa [listNames, Function.comp_def] using h.2.2.1)
  induction c with
  | none => exact ⟨FitMemory.empty .., ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩
  | more _ c n f ih => exact ⟨f, (call_final ih.1 ih.2.1 c n).1, apart_step ih.1 ih.2.1 ih.2.2 c n⟩

end Refine.Frazil.Holder
