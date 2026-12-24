import HelpedWhiteout.Proof.BridgeHooks
import HelpedWhiteout.Proof.BridgeRecord
/-! # Each move runs alike under both hosts and keeps the match, unless two dealt requests get one digest -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {g : Table G} {c : Drawn G} {m : Mem G} {J : Core G} {p : ℕ} {a : Process G}

/-! ## The places of a batch -/
theorem pair_made {i : Party G} {b : Batch G} {k : ℕ} (fits : J.L.Fits (shape b)) (hi : i ∈ b.M \ G.C) (free : Free J (b.rid, k, i)) :
    Pair g c (made p i b k) J Never fun o J' => Grown (shape b) (· = (b.rid, k, i)) J J' ∧ Done J' p b.S (b.rid, k, i) o.1 := by
  unfold made; split_ifs with s
  · refine .map ((pair_commit ⟨fits, mem_sdiff.2 ⟨s, (mem_sdiff.1 hi).2⟩, free.1⟩).mono (fun _ => id) ?_)
    rintro o _ ⟨v, rfl⟩
    refine ⟨⟨fun β e => List.mem_cons.1 e, fun _ _ => .rfl, fun x n => ⟨update_of_ne n .., update_of_ne n .., fun p' => ?_⟩, rfl, rfl⟩,
      fun _ => ⟨_, update_self .., rfl, rfl, nofun, (update_self ..).trans (update_self (b.rid, k, i) v J.tok).symm⟩, fun n => (n s).elim⟩
    exact update_of_ne (fun e => n (Prod.mk.inj e).2) ..
  · refine .map ((pair_lend ⟨fits, mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, s⟩, (mem_sdiff.1 hi).2⟩, free.2⟩).mono (fun _ => id) ?_)
    rintro o _ rfl
    exact ⟨⟨fun β e => List.mem_cons.1 e, fun x n => List.mem_cons.trans (or_iff_right n), fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩,
      fun e => (s e).elim, fun _ => .head _⟩
theorem pair_batch {i : Party G} {b : Batch G} (hi : i ∈ b.M \ G.C) {n : ℕ} (e : Fin n → ℕ) (he : Injective e) (fits : J.L.Fits (shape b))
    (free : ∀ k, Free J (b.rid, e k, i)) : Pair g c (each n fun k => made p i b (e k)) J Never fun v J' =>
      Grown (shape b) (fun x => ∃ k, x = (b.rid, e k, i)) J J' ∧ ∀ k, Done J' p b.S (b.rid, e k, i) (v k).1 := by
  induction n generalizing J with
  | zero => exact .pure ⟨.refl .., nofun⟩
  | succ n ih =>
    have ne (k : Fin n) : ((b.rid, e k.succ, i) : Label G) ≠ (b.rid, e 0, i) := fun r =>
      Fin.succ_ne_zero k (he (Prod.mk.inj (Prod.mk.inj r).2).1)
    refine (pair_made fits hi (free 0)).bind fun o J₁ ⟨g₁, d₁⟩ => ?_
    refine (ih (fun k => e k.succ) (he.comp (Fin.succ_injective n)) (g₁.fits fits) fun k => g₁.free (ne k) (free k.succ)).bind
      fun v J₂ ⟨g₂, d₂⟩ => .pure ⟨g₁.trans g₂ (fun x r => ⟨0, r⟩) fun x ⟨k, r⟩ => ⟨k.succ, r⟩, fun k => ?_⟩
    cases k using Fin.cases
    exacts [g₂.done (fun ⟨k, r⟩ => ne k r.symm) d₁, d₂ _]

/-! ## The moves -/
/-- A request that returns a reply runs alike, and keeps the match. -/
abbrev Alike (g : Table G) (c : Drawn G) (J : Core G) {α : Type} (q : Code G (α × Mem G)) : Prop :=
  Pair g c q J (fun r => ¬ Apart r.2) fun r J' => Match r.2 J'
variable (h : Match m J)
include h
theorem alike_within {x f} (hf : Ok m x → ∀ a, m.procs p = some a → Alike g c J (f a)) : Alike g c J (within m p x f) := by
  unfold within; split_ifs with ok
  swap; · exact .pure h
  rcases e : m.procs p with _ | a
  exacts [.pure h, hf ok a e]
theorem alike_held {rid} {f : Holding G → Code G (Option (Reply G) × Mem G)} (hf : ∀ k, a.held rid = some k → Alike g c J (f k)) :
    Alike g c J ((a.held rid).elim (pure (none, m)) f) := by
  rcases e : a.held rid with _ | k
  exacts [.pure h, hf k e]
variable (bi : Book.Inv G.board m) (tr : Bytes)
include bi
theorem alike_deal (r keep) : Alike g c J (step tr m (.deal p r keep)) := by
  refine .after (quiet_ask _) fun rid => alike_within h fun ok a ha => ?_
  split_ifs with d
  swap; · exact .pure (h.calm (calm_full ha d ..))
  generalize hb : (⟨r, rid⟩ : Batch G) = b at *
  obtain rfl : r = b.toOrder := by rw [← hb]
  obtain ⟨a', ha', sh, mk, nonce, -⟩ := ok
  cases ha.symm.trans ha'
  by_cases one : ∀ i b', m.Did i b' → b'.rid = b.rid → b' = b
  swap
  · refine .dead (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ ap => one fun i b' ⟨sv, o, e⟩ => ?_)
    rw [next, Book.next_deal ha (d.1 rfl) (d.2 a ha rfl)] at ap
    exact ap _ _ _ _ _ _ _ _ (.head _) (.tail _ e)
  have new (b') (e : m.Did a.i b') : b'.rid ≠ b.rid := fun r => (bi.nonce p a _ ha nonce).2.1 b' e (by rw [one _ b' e r])
  refine (pair_batch (mem_sdiff.2 ⟨mk, bi.honest p a ha⟩) Fin.val Fin.val_injective (h.fits sh one) fun k => h.free new k).bind
    fun out J' ⟨gr, dn⟩ => .after (quiet_tags ..) fun tag => .pure (h.deal bi ha d new keep _
      (gr.trans (.refl _ Never _) (fun x ⟨k, r⟩ => r ▸ ⟨rfl, rfl⟩) nofun) fun k hk => ?_)
  simpa only [dif_pos hk] using dn ⟨k, hk⟩
theorem alike_reveal (msg rid k L sum) : Alike g c J (step tr m (.reveal p msg rid k L sum)) := by
  refine .after (quiet_ask _) fun o => alike_within h fun ok a ha => alike_held h fun hd hh => ?_
  obtain ⟨a', ha', hd', hh', ready, t, ht, once, cm⟩ := ok
  cases ha.symm.trans ha'; cases hh.symm.trans hh'
  obtain ⟨u, e, u1, u2, u3, s⟩ := h.live p (rid, k, a.i) t ⟨a, hd, ha, rfl, hh, ht⟩
  obtain ⟨r, -, -, lent, -, tk⟩ := bi.held p a rid hd ha hh
  refine (pair_reveal (rq := ⟨rid, k, L, take 64 o, sum⟩) e ⟨h.fits_held bi ha hh, r, u2.trans (once rfl), u1.trans cm, fun j hj => ?_⟩ s).bind fun sd J' e' => .pure ?_
  · exact r ▸ h.lends j hd.b (lent ready j hj) (mem_sdiff.1 (mem_sdiff.1 hj).1).2 k (tk k t ht).2.1
  · exact e' ▸ h.reveal bi ha hh msg e (u1.trans cm) u3 s
theorem alike_answer (rid k sd) : Alike g c J (step tr m (.answer p rid k sd)) := by
  refine alike_within h fun ok a ha => alike_held h fun hd hh => ?_
  obtain ⟨a', ha', hd', hh', t, ht, hb⟩ := ok
  cases ha.symm.trans ha'; cases hh.symm.trans hh'
  obtain ⟨rq, hb⟩ := Option.ne_none_iff_exists'.1 hb
  have ht : hd.token k = some t := ht
  obtain ⟨u, e, -, u2, u3, s⟩ := h.live p (rid, k, a.i) t ⟨a, hd, ha, rfl, hh, ht⟩
  obtain ⟨r, -, -, -, -, tk⟩ := bi.held p a rid hd ha hh
  obtain ⟨rfl, rfl, -⟩ := (tk k t ht).2.2.2 rq hb
  simp only [ht, Option.bind_some, hb, Option.elim]
  refine (pair_answer sd (b := shape hd.b) (by rwa [← r] at e) (u2.trans hb) ⟨h.fits_held bi ha hh, u3⟩ (bi.honest p a ha) s).bind fun o J' e' => .pure ?_
  have := h.answer bi ha hh ht hb e o
  rw [e', show (shape hd.b).rid = rq.rid from r]; exact this
theorem alike_step (x : Move G) : Alike g c J (step tr m x) := by
  cases x with
  | ask y => exact .after (quiet_ask y) fun _ => .pure h
  | peek => exact .pure h
  | start p i => refine .pure ?_; dsimp only; split_ifs; exacts [h.calm (calm_start i), h]
  | restore i sv => refine .pure ?_; dsimp only; split_ifs; exacts [h.calm (calm_restore i sv), h]
  | hello p => exact .draw fun x _ => alike_within h fun _ a ha => .pure (h.calm (calm_hello ha x))
  | deal p r keep => exact alike_deal h bi tr r keep
  | admit p rid all tag =>
    refine alike_within h fun _ a ha => alike_held h fun hd hh => .after (quiet_allTrue ..) fun t => ?_
    split_ifs; exacts [.pure (h.calm (calm_admit ha hh all)), .pure h]
  | reveal p msg rid k L sum => exact alike_reveal h bi tr msg rid k L sum
  | answer p rid k sd => exact alike_answer h bi tr rid k sd
  | close p rid =>
    exact alike_within h fun _ a ha => alike_held h fun hd hh => .after (quiet_tags ..) fun t => .pure (h.calm (calm_close ha hh))
  | settle p t R tag =>
    refine alike_within h fun _ a ha => .after (by cases R; exacts [trivial, quiet_allTrue ..]) fun t => ?_
    split_ifs; exacts [.pure (h.calm (calm_settle ha ..)), .pure h]
end HelpedWhiteout.Bridge
