import HelpersCores.Proof.Signing
/-! # The honest signers keep the rules -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request)
open NunatakCores.Plain (Widths Ask Seen Safe Inv truly Runs safe_of Shut newKey ruled accepted)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {L : Locks} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {c : Cells Γ L} {s : Seen p} {V : Vault p}

theorem Whole.move (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {n r} (hr : B.At n r) (x : Move p Γ) :
    Goes ω Q g key (fun o c s V => Whole ω Q g key o.2 c s V) (B.move ω g Q key.pub n r x) c s V := by
  cases x with
  | same x => exact (Goes.ite_iff ..).2 ⟨fun h => i.lifted (i.base.act ok hr x) (i.stays ok hr x h), fun _ => i⟩
  | vouch j => exact (Goes.ite_iff ..).2 ⟨fun h => i.vouch hr h.1 h.2.1 h.2.2.1 h.2.2.2, fun _ => i⟩
  | pass => exact (Goes.ite_iff ..).2 ⟨fun h => i.pass hr h.1 h.2.1 h.2.2.1 h.2.2.2, fun _ => i⟩
  | take j => exact (Goes.ite_iff ..).2 ⟨fun h => (Goes.ite_iff ..).2 ⟨i.take ok hr h, fun _ => i⟩,
      fun _ => i.lifted (i.base.act ok hr (.fail j)) (i.stays ok hr (.fail j) trivial)⟩
  | spoil => exact (Goes.ite_iff ..).2 ⟨fun h => i.spoil hr h.1 h.2, fun _ => i⟩
  | reply k j w =>
    simp only [Book.move]
    split
    next v h => exact i.reply h w rfl
    next => exact i
  | bits k j b =>
    simp only [Book.move]
    split
    next st v h =>
      obtain ⟨-, r', x, d, -⟩ := i.base.sound.phase _ _ _ _ h
      cases hr.unique x
      exact (Goes.ite_iff ..).2 ⟨i.spend (a := (n, k)) hr h (by rintro _ rfl; exact ⟨d, .inr ⟨b, rfl⟩⟩), fun _ => i⟩
    next => exact i
  | third k j =>
    simp only [Book.move]
    split
    next st v h => exact (Goes.ite_iff ..).2 ⟨i.third (a := (n, k)) hr h, fun _ => i⟩
    next => exact i
  | fourth k j u =>
    simp only [Book.move]
    split
    next st v κ h1 h2 =>
      rw [Goes.pure_iff]; dsimp only; split_ifs with h
      exacts [i.fourth h1 h2 h.1 h.2, i.close ..]
    next => exact i
  | low k b =>
    simp only [Book.move]
    cases e : Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => exact i
    | some v =>
      refine (Goes.ite_iff ..).2 ⟨fun h => (Goes.map_iff ..).2 ?_, fun _ => i⟩
      have sp := i.spentAll (a := (n, k)) hr (.inr ⟨b, rfl⟩) h.1
      obtain ⟨a1, a2, a3, a4⟩ := i.ready ok (a := (n, k)) hr (common_some e) sp h.2
      have al : s.Allows ω Q (.low (n, k) b v.chal) := ⟨a2, a1 ▸ a3⟩
      refine ⟨safe_of al, fun o ho => ⟨inv_low ok i.base i.extra.quiet al (a1 ▸ a4) o ho, ?_, i.ripe.later fun _ u => safe_note i.base u al ho⟩⟩
      have := i.opens ok (a := (n, k)) hr (common_some e) sp a3
      simp only [Seen.note, a1]; exact this _
  | resp k =>
    simp only [Book.move]
    cases e : Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => exact i
    | some v =>
      refine (Goes.ite_iff ..).2 ⟨fun h => (Goes.map_iff ..).2 ?_, fun _ => i⟩
      have sp := i.spentAll (a := (n, k)) hr (.inl rfl) h.1
      obtain ⟨a1, a2, a3, a4⟩ := i.ready ok (a := (n, k)) hr (common_some e) sp h.2
      have al : s.Allows ω Q (.resp (n, k) v.chal) := ⟨a2, a1 ▸ a3⟩
      refine ⟨safe_of al, fun o ho => ⟨inv_resp ok i.base i.extra.quiet al (a1 ▸ a4) o ho, ?_, i.ripe.later fun _ u => safe_note i.base u al ho⟩⟩
      have := i.opens ok (a := (n, k)) hr (common_some e) sp a3
      simp only [Seen.note, a1]; exact this _
  | stored k =>
    simp only [Book.move]
    cases B.rounds (n, k) with
    | none => exact i
    | some κ => exact (Goes.ite_iff ..).2 ⟨fun h => (Goes.map_iff ..).2 (i.stored ok (a := (n, k)) hr h.1 (common_none h.2.1) h.2.2), fun _ => i⟩
  | locks k j =>
    simp only [Book.move]
    refine (Goes.ite_iff ..).2 ⟨fun h => ?_, fun _ => i⟩
    split
    next v u κ h1 h2 h3 =>
      refine (Goes.ite_iff ..).2 ⟨fun sh => (Goes.map_iff ..).2 fun o ho => ⟨i.base, i.extra, i.ripe.lock (fun y e => ?_) ho⟩, fun _ => i⟩
      simp only [Op.sums.injEq, Option.some.injEq, Prod.mk.injEq] at e
      exact i.true ok (a := (n, k)) hr (common_some h1) (common_some h2) h3 sh (value_inj _ _ _ (e.2.trans e.1.symm))
    next => exact (Goes.map_iff ..).2 fun o ho => ⟨i.base, i.extra, i.ripe.lock (fun _ e => by cases e) ho⟩
  | uncover k j =>
    refine (Goes.map_iff ..).2 fun o ho => ?_
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    simp only [← Prog.pure_eq, Goes.pure_iff, update_eq_self]
    split_ifs with h
    · obtain ⟨x, γ, h, -⟩ := h
      exact ⟨i.base, { i.extra with }, i.ripe.cells, fun a l u => (mem_grow.1 u).elim (fun z => z.1 ▸ i.ripe.cells _ j x γ h) (i.ripe.uncovered a l)⟩
    · exact i
  | release k =>
    refine (Goes.ite_iff ..).2 ⟨fun h => (Goes.map_iff ..).2 ⟨i.ripe.uncovered _ _ (h _ (ok.hidden _)), fun o ho => ?_⟩, fun _ => i⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact i

theorem Whole.step (ok : Γ.Ok) (i : Whole ω Q g key B c s V) (x : Call p Γ L) :
    Goes ω Q g key (fun o c s V => Whole ω Q g key o.2 c s V) (Book.step ω g Q key.pub x B) c s V := by
  cases x with
  | propose r => exact i.lifted (i.base.step ok (.propose r)) ⟨i.propose r, fun _ => id⟩
  | drop j y =>
    refine i.lifted (i.base.step ok (.drop j y)) ⟨?_, fun _ => id⟩
    dsimp only; split
    next a h =>
      exact i.extra.decay (st := B.status) (k := ((B.toBook.close j a).mark j (· = y) .dropped).kept) (ph := (B.toBook.close j a).phase)
        (fun _ _ => .inl rfl) (fun l z d => mark_dead _ j _ _ (fun _ _ => .inl rfl) l z
          (mark_dead B.toBook j (B.kept j · = some (.bound a)) .free (fun _ u => .inr (.inr (.inr ⟨a, u⟩))) l z d)) fun l a' x h => by
          rw [NunatakCores.Plain.Book.close, NunatakCores.Plain.Book.setPhase_phase] at h
          split_ifs at h; exact h
    next => exact i.extra.drop ..
    next => exact { shut := i.extra.shut }
  | restart j =>
    refine i.lifted (i.base.step ok (.restart j)) ⟨i.extra.decay (fun l n => ?_) (fun l y => ?_) fun l a x => ?_, fun _ => id⟩ <;> by_cases e : l = j
    · subst e; rw [update_self]; split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl rfl]
    · rw [update_of_ne e]; exact .inl rfl
    · subst e; rw [update_self]; exact fun _ => .inl rfl
    · rw [update_of_ne e]; exact id
    · subst e; rw [update_self]; nofun
    · rw [update_of_ne e]; exact id
  | move n x =>
    simp only [Book.step]
    cases e : B.requests[n]? with
    | none => exact i
    | some r => exact i.move ok e x
  | cover a j γ => exact (Goes.map_iff ..).2 fun o ho => ⟨i.base, i.extra, i.ripe.lock (fun _ e => by cases e) ho⟩
end HelpersCores
