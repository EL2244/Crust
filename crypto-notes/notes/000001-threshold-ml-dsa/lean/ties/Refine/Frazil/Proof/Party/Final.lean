import Refine.Frazil.Proof.Party.Rules
/-! # Names over time -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Ready Mark)
open seed_engine (Abort)
open Common (Bytes)
open frazil.stock (Held)

theorem attempt_iff {s : Store} {x : Ident} {a} : s.attempt x = some a ↔ s.held x.1 = some a.2 ∧ a.2.attempts.val[x.2]? = some (some a.1) := by
  obtain ⟨a, h⟩ := a
  unfold Store.attempt
  rcases s.held x.1 with _ | g
  · simp
  · rcases e : g.attempts.val[x.2]? with _ | _ | b <;> simp [e] <;> aesop
theorem kit_iff {s : Store} {x : Ident} {a} : s.kit x = some a ↔ s.held x.1 = some a.2 ∧ a.2.kits.val[x.2]? = some (some a.1) := by
  obtain ⟨a, h⟩ := a
  unfold Store.kit
  rcases s.held x.1 with _ | g
  · simp
  · rcases e : g.kits.val[x.2]? with _ | _ | b <;> simp [e] <;> aesop
/-- What a batch keeps, place by place. -/
structure Aged (h h' : Held) : Prop where
  rid : (h'.rid, h'.turn, h'.steps) = (h.rid, h.turn, h.steps)
  attempts : ∀ (i : ℕ) a', h'.attempts.val[i]? = some (some a') → ∃ a : Ready, h.attempts.val[i]? = some (some a) ∧
    a' = { a with w := a'.w, d := a'.d, mark := a'.mark } ∧ (a.mark ≠ .Sent → a'.w = a.w ∧ a'.d = a.d ∧ a'.mark ≠ .Sent)
  kits : ∀ (i : ℕ) k', h'.kits.val[i]? = some (some k') → ∃ k, h.kits.val[i]? = some (some k) ∧ k'.1 = k.1 ∧ (k.2 = .Masked → k'.2 = .Masked)
  coins : ∀ i : ℕ, h'.coins.val[i]? = some true → h.coins.val[i]? = some true
  signers : h'.signers = h.signers
theorem Aged.refl (h : Held) : Aged h h :=
  ⟨rfl, fun _ a e => ⟨a, e, rfl, fun c => ⟨rfl, rfl, c⟩⟩, fun _ k e => ⟨k, e, rfl, id⟩, fun _ e => e, rfl⟩
theorem stays_of {s s' : Store} {x : Ident} (H : ∀ h', s'.held x.1 = some h' → ∃ h, s.held x.1 = some h ∧ Aged h h') : Stays s s' x := by
  refine ⟨fun a' e => ?_, fun k' e => ?_, fun ⟨h', e1, e2⟩ => ?_, fun h' e => (H h' e).imp fun _ k => ⟨k.1, k.2.signers⟩⟩
  · obtain ⟨e1, e2⟩ := attempt_iff.1 e
    obtain ⟨h, f1, f2⟩ := H _ e1
    obtain ⟨a, g1, g2⟩ := f2.attempts _ _ e2
    exact ⟨(a, h), attempt_iff.2 ⟨f1, g1⟩, f2.rid, g2⟩
  · obtain ⟨e1, e2⟩ := kit_iff.1 e
    obtain ⟨h, f1, f2⟩ := H _ e1
    obtain ⟨a, g1, g2⟩ := f2.kits _ _ e2
    exact ⟨(a, h), kit_iff.2 ⟨f1, g1⟩, congrArg (·.1) f2.rid, g2⟩
  · obtain ⟨h, f1, f2⟩ := H _ e1
    exact ⟨h, f1, f2.coins _ e2⟩
theorem Stays.refl (s : Store) (x : Ident) : Stays s s x := stays_of fun h e => ⟨h, e, .refl h⟩
theorem Stays.trans {s s' s'' : Store} {x : Ident} (a : Stays s s' x) (b : Stays s' s'' x) : Stays s s'' x := by
  refine ⟨fun y e => ?_, fun y e => ?_, fun e => a.2.2.1 (b.2.2.1 e), fun y e =>
    let ⟨z, e1, e2⟩ := b.2.2.2 y e; let ⟨u, f1, f2⟩ := a.2.2.2 z e1; ⟨u, f1, e2.trans f2⟩⟩
  · obtain ⟨z, e1, e2, e3, e4⟩ := b.1 y e
    obtain ⟨u, f1, f2, f3, f4⟩ := a.1 z e1
    refine ⟨u, f1, e2.trans f2, by rw [e3, f3], fun c => ?_⟩
    obtain ⟨g1, g2, g3⟩ := f4 c
    obtain ⟨g4, g5, g6⟩ := e4 g3
    exact ⟨g4.trans g1, g5.trans g2, g6⟩
  · obtain ⟨z, e1, e2, e3, e4⟩ := b.2.1 y e
    obtain ⟨u, f1, f2, f3, f4⟩ := a.2.1 z e1
    exact ⟨u, f1, e2.trans f2, e3.trans f3, fun c => e4 (f4 c)⟩
theorem Later.aged {h h' : Held} (l : Later Loose Unmasked h' h) : Aged h h' := by
  refine ⟨by rw [l.names.2.1, l.names.2.2.1, l.names.2.2.2], fun i a' e => ?_, fun i k' e => ?_, l.coins, l.signers⟩
  · obtain ⟨a, e1, e2, e3⟩ := l.attempts i a' e
    refine ⟨a, e1, by rw [e2], fun c => ⟨by rw [e2], by rw [e2], ?_⟩⟩
    rcases e3 with e3 | e3
    exacts [e3 ▸ c, e3.2]
  · obtain ⟨k, e1, e2, e3⟩ := l.kits i k' e
    refine ⟨k, e1, e2, fun c => ?_⟩
    rcases e3 with e3 | e3
    exacts [e3.trans c, absurd c e3]
theorem Took.aged {h h' : Held} {b} (t : Took h b h') : Aged h h' := by
  refine ⟨by rw [t.1], fun i a' e => ?_, fun i k e => ⟨k, by rw [t.1] at e; exact e, rfl, id⟩, fun i e => by rw [t.1] at e; exact e,
    by rw [t.1]⟩
  have hi : i < h.attempts.val.length := t.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  have := t.2.2 i _ (List.getElem?_eq_getElem hi)
  rcases ea : h.attempts.val[i] with _ | a
  · rw [ea] at this
    exact absurd (e.symm.trans this) (by simp)
  · rw [ea] at this
    refine ⟨a, by rw [List.getElem?_eq_getElem hi, ea], ?_⟩
    by_cases c : a.mark = .Sent
    · rw [show (some a).filter (·.mark = .Sent) = some a by simp [c]] at this
      obtain ⟨y, e1, e2, -⟩ := this
      obtain rfl : y = a' := by simpa using e1.symm.trans e
      exact ⟨by rw [e2], fun d => absurd c d⟩
    · rw [show (some a).filter (·.mark = .Sent) = none by simp [c]] at this
      obtain rfl : a = a' := by simpa using (show h'.attempts.val[i]? = some (some a) from this).symm.trans e
      exact ⟨rfl, fun d => ⟨rfl, rfl, d⟩⟩
theorem held_of_mem {s : Store} (a : Apart s) {h} (hm : h ∈ s) : s.held (bytes h.digest.val) = some h := by
  rcases e : s.held (bytes h.digest.val) with _ | h'
  · rw [held_eq_find, List.find?_eq_none] at e
    exact absurd (by simp) (e h hm)
  · obtain ⟨c, hm'⟩ := held_prefix e
    rw [a.unique hm' hm (bytes_eq.1 (whole_eq (by simp) c).symm)]
theorem Fol.final {seen} {m m' : Memory} (f : Fol Loose Unmasked m.store m'.store) (k : Known seen m) :
    Known seen m' ∧ ∀ x : Ident, x.1.length = 64 → Stays m.store m'.store x := by
  refine ⟨⟨f.apart k.1, fun h' hm => ?_⟩, fun x hx => stays_of fun h' e => ?_⟩
  · obtain ⟨h, hh, l, -⟩ := sub_mem f h' hm
    exact l.names.1 ▸ k.2 h hh
  · obtain ⟨c, hm⟩ := held_prefix e
    obtain ⟨h, hh, l, -⟩ := sub_mem f h' hm
    exact ⟨h, by rw [whole_eq hx c, l.names.1]; exact held_of_mem k.1 hh, l.aged⟩
theorem call_final {aes s seen m g m'} (f : FitMemory s.share.group.profile s.share.me.val m) (k : Known seen m) (c : Call aes s m g m')
    (n : ∀ x ∈ g, x ∉ seen) : Known (seen ++ g.toList) m' ∧ ∀ x : Ident, x.1 ∈ seen → x.1.length = 64 → Stays m.store m'.store x := by
  have of {m'} (x : Fol Loose Unmasked m.store m'.store) : Known (seen ++ (none : Option Bytes).toList) m' ∧
      ∀ x : Ident, x.1 ∈ seen → x.1.length = 64 → Stays m.store m'.store x := ⟨by simpa using (x.final k).1, fun y _ => (x.final k).2 y⟩
  cases c with
  | salt b => exact of (settle_step 1024 f b).1
  | sign A b x e => exact of (sign_step f x e)
  | announce A b x e => exact of (sign_step f x e)
  | approve A d => exact of (by rw [(approve_fit f s A d).2]; exact .refl _)
  | decline d =>
    obtain e | ⟨i, e⟩ := decline_eq (p := s.share.group.profile) (m := m) d <;> rw [e]
    exacts [of (.refl _), of (close_never f i).any]
  | withdraw => exact of (closeAll_step f _).1.any
  | discard => exact of (.sublist (List.nil_sublist _))
  | take i h b h' e t =>
    have d : h'.digest = h.digest := by rw [t.1]
    refine ⟨⟨?_, fun y hy => ?_⟩, fun x _ _ => stays_of fun y ey => ?_⟩
    · show ((m.store.set i h').map (·.digest)).Nodup
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 e
      have : (m.store.map (·.digest)).set i h.digest = m.store.map (·.digest) := List.ext_getElem (by simp) fun n _ _ => by
        by_cases c : i = n
        · subst c; simp [e]
        · simp [List.getElem_set, c]
      rw [List.map_set, d, this]
      exact k.1
    · rcases List.mem_or_eq_of_mem_set hy with c | rfl
      · simpa using k.2 y c
      · simpa [d] using k.2 h (List.mem_of_getElem? e)
    · rcases held_set m.store e d x.1 with c | ⟨c, c'⟩
      · exact ⟨y, c ▸ ey, .refl y⟩
      · obtain rfl : h' = y := Option.some.inj (c'.symm.trans ey)
        exact ⟨h, c, t.aged⟩
  | verdict h _ =>
    have n := n _ rfl
    refine ⟨⟨?_, fun y hy => ?_⟩, fun x hx hl => stays_of fun y ey => ⟨y, ?_, .refl y⟩⟩
    · show ((m.store ++ [h]).map (·.digest)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨k.1, by simp, fun a ha b hb c => n ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = h.digest := by simpa using hb
      exact c ▸ k.2 y hy
    · rcases List.mem_append.1 hy with c | c
      · exact List.mem_append_left _ (k.2 y c)
      · simp [List.mem_singleton.1 c]
    · rw [held_eq_find] at ey ⊢
      rw [List.find?_append] at ey
      rcases e : List.find? (fun h : Held => decide (x.1 <+: bytes h.digest.val)) m.store with _ | z
      · rw [e, Option.none_or, ← held_eq_find] at ey
        obtain ⟨c, hm⟩ := held_prefix ey
        obtain rfl := List.mem_singleton.1 hm
        exact absurd (whole_eq hl c ▸ hx) n
      · rw [e] at ey; exact ey

theorem singles_holds : Singles := by
  refine ⟨List.nodup_nil, fun aes s m g m' f a c => ?_, fun m a => ⟨?_, fun x hx h hh h' hh' c c' => ?_⟩⟩
  · have of {m' : Memory} (x : Fol Loose Unmasked m.store m'.store) : Single m' :=
      List.Nodup.sublist (sub_map _ (fun _ _ h => by rw [h.1.names.1]) x) a
    cases c with
    | salt b => exact of (settle_step 1024 f b).1
    | sign A b x e => exact of (sign_step f x e)
    | announce A b x e => exact of (sign_step f x e)
    | approve A d => exact of (by rw [(approve_fit f s A d).2]; exact .refl _)
    | decline d =>
      obtain e | ⟨i, e⟩ := decline_eq (p := s.share.group.profile) (m := m) d <;> rw [e]
      exacts [of (.refl _), of (close_never f i).any]
    | withdraw => exact of (closeAll_step f _).1.any
    | discard => exact List.nodup_nil
    | take i h b h' e t =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
      have d : h'.digest = m.store[i].digest := by rw [t.1]
      show ((m.store.set i h').map _).Nodup
      rw [List.map_set, d, ← List.getElem_map (fun h : Held => (bytes h.digest.val).take 8) (h := by simpa using hi), List.set_getElem_self]
      exact a
    | verdict h n =>
      show ((m.store ++ [h]).map _).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨a, by simp, fun u hu v hv c => n ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      obtain rfl : v = (bytes h.digest.val).take 8 := by simpa using hv
      exact ⟨y, hy, c ▸ List.take_prefix ..⟩
  · exact .of_map (fun d : Digest => (bytes d.val).take 8) (by simpa [Single, Function.comp_def] using a)
  · exact List.inj_on_of_nodup_map a hh' hh (by rw [← hx, ← List.prefix_iff_eq_take.1 c, ← List.prefix_iff_eq_take.1 c'])

theorem final_holds : Final := by
  refine ⟨⟨List.nodup_nil, nofun⟩, fun aes s seen m seen' m' f k c => ?_⟩
  suffices h : FitMemory s.share.group.profile s.share.me.val m' ∧ seen ⊆ seen' ∧ Known seen' m' ∧
      ∀ x : Ident, x.1 ∈ seen → x.1.length = 64 → Stays m.store m'.store x from h.2.2
  induction c with
  | none => exact ⟨f, fun _ h => h, k, fun x _ _ => .refl _ x⟩
  | more _ c n f' ih =>
    obtain ⟨a, b⟩ := call_final ih.1 ih.2.2.1 c n
    exact ⟨f', fun _ h => List.mem_append_left _ (ih.2.1 h), a, fun x hx hl => (ih.2.2.2 x hx hl).trans (b x (ih.2.1 hx) hl)⟩

end Refine.Frazil.Holder
