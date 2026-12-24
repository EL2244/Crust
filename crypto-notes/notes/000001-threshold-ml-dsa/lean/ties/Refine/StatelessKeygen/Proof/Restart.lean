import Refine.StatelessKeygen.Proof.RestartSource
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # The states that a party reaches, their disks read back, and the claim on restarts -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical
open nunatak_stateless (Abort)

variable {C : Calls} {j : ℕ} {u : Purpose} {sk : Bytes} {p : Party}
theorem on_ok {d} (e : C.on j u sk d = .ok p) : (j < 4 ∧ C.Serves u ∧ C.secretName sk = some (C.nameOf u.ids[j]!) ∧
    d.rules = u.rules ∧ d.π = C.digest u ∧ d.me = j) ∧ p = ⟨sk, d, fun _ => [], none, none⟩ := by
  unfold Calls.on at e
  split_ifs at e with c
  cases e; exact ⟨c, rfl⟩
theorem blank {r π me d lost σ} (e : C.on j u sk (.start r π me d lost σ) = .ok p) (hd : d < 4) (hσ : σ.length = 64) :
    Inv C j u sk p ∧ Agree (C.env u) p := by
  obtain ⟨c, rfl⟩ := on_ok e
  exact ⟨⟨⟨c, ⟨rfl, hd, hσ⟩, ⟨by simp [Disk.start], nofun⟩, nofun, nofun, nofun, nofun⟩, Iff.rfl, nofun⟩, nofun⟩
theorem restored {x} (e : C.restore j u sk x = .ok p) : Inv C j u sk p ∧ Agree (C.env u) p := by
  unfold Calls.restore at e
  cases hd : C.readDisk x <;> rw [hd] at e
  · cases e
  rename_i d
  have z := disk_sized hd
  simp only [bind, Except.bind] at e
  cases ho : C.on j u sk d <;> rw [ho] at e
  · cases e
  obtain ⟨c, rfl⟩ := on_ok ho
  obtain rfl := c.2.2.2.2.2
  dsimp only at e
  split_ifs at e with s
  obtain ⟨s1, s2, s3, s4⟩ := s
  have b (f) : Base C d.me u sk ⟨sk, d, fun _ => [], none, f⟩ := ⟨c, ⟨rfl, z.head⟩, z.named,
    fun i y h => ⟨(z.parts i y h).1, s2 i y h, (z.parts i y h).2⟩,
    fun m h => ⟨⟨(s3 m h).1.1, (z.mark m h).1, (s3 m h).1.2⟩, (z.mark m h).2, (s3 m h).2⟩,
    fun m h => ⟨⟨(s4 m h).1.1, (z.commits m h).1, (s4 m h).1.2⟩, (z.commits m h).2, (s4 m h).2⟩, nofun⟩
  split at e
  · rename_i m l hm hl
    split at e
    swap; · cases e
    rename_i f hf
    split_ifs at e with t
    cases e
    obtain ⟨on, fac⟩ := derived hf
    obtain ⟨a1, a2⟩ := z.last l hl
    refine ⟨⟨b _, by simp [hl], fun l' h' _ g => ?_⟩, fun l' h' _ g => ?_⟩ <;> cases hl.symm.trans h' <;> cases g
    · exact ⟨m, hm, ⟨on.1, fac, on.2.1⟩, ⟨_, on⟩, ⟨⟨t.1, fun y h => (a1.2 y h).2, t.2.2.1⟩, t.2.2.2.1⟩,
        fun W g y h => ⟨(a2 W g y h).1, (a2 W g y h).2.1, (a2 W g y h).2.2, t.2.2.2.2 W g y h⟩⟩
    · exact ⟨on.2.2.1, on.2.2.2, t.2.1⟩
  · rename_i n
    cases e
    have : d.last = none := Option.eq_none_iff_forall_ne_some.2 fun l hl =>
      let ⟨m, hm⟩ := Option.isSome_iff_exists.1 (s1 (by simp [hl])); n m l hm hl
    exact ⟨⟨b _, by simp [this], nofun⟩, fun _ _ => nofun⟩
theorem reached (S : C.Sound j u sk) {R} (h : Reached C j u sk R p) :
    Inv C j u sk p ∧ ((∀ a b, R a b → Calm a b) → Agree (C.env u) p) := by
  have seed (d f) : (C.purposeSeed sk (C.digest u) d f).length = 64 := by simp [Calls.purposeSeed, Calls.G, Calls.Gat]
  induction h with
  | new e => exact (blank e (by omega) (seed ..)).imp_right fun a _ => a
  | redraw e =>
    unfold Calls.redraw at e
    split_ifs at e with c
    exact (blank e (by omega) (seed ..)).imp_right fun a _ => a
  | @afterLoss x _ e =>
    unfold Calls.afterLoss at e
    cases hd : C.readHead x <;> rw [hd] at e
    · cases e
    obtain ⟨-, a, b, c⟩ := head_sized hd
    rw [c] at e
    exact (blank e a b).imp_right fun a _ => a
  | restore e => exact (restored e).imp_right fun a _ => a
  | next _ n r ih => exact ⟨(next S ih.1 n).inv, fun c => (next S ih.1 n).agree (ih.2 c) (c _ _ r)⟩

theorem fits {s : Sigs} (h : SigsFit j s) : s.Fits := by
  refine ⟨?_, fun x m => ⟨h.1.1 x m, h.2.1 x m⟩⟩
  simpa using (h.1.2.subperm (l₂ := List.range 4) fun i m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact List.mem_range.2 (h.1.1 x hx)).length_le
theorem whole (S : C.Sound j u sk) (h : Inv C j u sk p) (n : ¬ (C.env u).SetsCollide p) : p.disk.Whole := by
  obtain ⟨hj, sv, -, hr, hπ, rfl⟩ := h.base.fixed
  refine ⟨⟨hr ▸ sv.1 ▸ S.rules, by simp [hπ, Calls.digest, Calls.Gat], hj, h.base.own.2⟩, h.base.named,
    fun i x e => ⟨(h.base.parts i x e).1, by have := (h.base.parts i x e).2.1; omega, (h.base.parts i x e).2.2⟩,
    fun m e => ⟨(h.base.mark m e).1.2.1, (h.base.mark m e).2.1⟩,
    fun m e => ⟨(h.base.commits m e).1.2.1, (h.base.commits m e).2.1⟩, fun l hl => ?_⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.both.2 (by simp [Option.mem_def.1 hl]))
  obtain ⟨m, -, g⟩ := h.ended l hl f hf
  refine ⟨⟨by simpa using congrArg List.length g.fit.1, fun v m => ?_⟩, fits g.finals.1, fun W i x e => ?_, fun W x a y b e => ?_⟩
  · have : v.length ∈ l.replies.map (·.length) := List.mem_map_of_mem m
    rw [g.fit.1] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold Vector14; omega
  · obtain ⟨a, b, c, d⟩ := g.sets W i x e
    exact ⟨a, b, c, by simp [← d, Calls.setHash, Calls.G, Calls.Gat]⟩
  · refine Prod.ext (by_contra fun ne => n ⟨f, hf, l, hl, W, _, _, x, a, y, b, ne, ?_⟩) e
    rw [(g.sets _ _ x a).2.2.2, (g.sets _ _ y b).2.2.2, e]
theorem back (S : C.Sound j u sk) (h : Inv C j u sk p) (a : Agree (C.env u) p) (n : ¬ (C.env u).SetsCollide p) :
    ∃ p', C.restore j u sk (C.diskBytes p.disk) = .ok p' ∧ p'.disk = p.disk ∧
      p'.final.map (fun f => (f.kd, f.ρ, f.t)) = p.final.map fun f => (f.kd, f.ρ, f.t) := by
  have me := h.base.fixed.2.2.2.2.2
  have s : (C.env u).SoundDisk p.disk := ⟨fun g => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 g
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.both.2 g)
      obtain ⟨m, hm, -⟩ := h.ended l hl f hf
      simp [Option.mem_def.1 hm], fun i x e => (h.base.parts i x e).2.1,
    fun m e => ⟨⟨(h.base.mark m e).1.1, me ▸ (h.base.mark m e).1.2.2⟩, (h.base.mark m e).2.2⟩,
    fun m e => ⟨⟨(h.base.commits m e).1.1, me ▸ (h.base.commits m e).1.2.2⟩, (h.base.commits m e).2.2⟩⟩
  simp only [Calls.restore, roundTrips_hold.disk C _ (whole S h n), Calls.on, if_pos h.base.fixed, bind, Except.bind, s,
    not_true, if_false]
  cases hl : p.disk.last with
  | none =>
    have : p.final = none := Option.not_isSome_iff_eq_none.1 fun g => by simpa [hl] using h.both.1 g
    refine ⟨⟨sk, p.disk, fun _ => [], none, none⟩, ?_, rfl, by rw [this]⟩
    split <;> simp_all
  | some l =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.both.2 (by simp [hl]))
    obtain ⟨m, hm, g⟩ := h.ended l hl f hf
    obtain ⟨a1, a2, a3⟩ := a l hl f hf
    obtain ⟨f', e⟩ : ∃ f', (C.env u).derive m.1 m.2.1 l.replies = .ok f' := by
      obtain ⟨k, e⟩ := g.fit.2.1
      simp only [Setting.derive, g.fit.1, not_true, if_false, e]
      exact ⟨_, rfl⟩
    obtain ⟨⟨-, b1, b2, b3⟩, -⟩ := derived e
    have k : f'.kd = f.kd := b1.trans g.fit.2.2.symm
    have r : f'.ρ = f.ρ ∧ f'.t = f.t := ⟨b2.trans a1.symm, b3.trans a2.symm⟩
    have t : (C.env u).SoundLast j f' l := ⟨g.finals.1.1, body_eq k r ▸ a3, g.finals.1.2.2, g.finals.2,
      fun W i x e => k ▸ (g.sets W i x e).2.2.2⟩
    refine ⟨⟨sk, p.disk, fun _ => [], none, some f'⟩, ?_, rfl, by simp [hf, k, r]⟩
    simp only [Option.mem_def.1 hm, e, t, if_true]

/-! ## Two chains to one kd -/

theorem code_inj : ∀ {v w : List Fq}, v.length = w.length → code v = code w → v = w := by
  have k : ∀ {v w : List Fq}, v.length = w.length → v.flatMap (n4 ·.val) = w.flatMap (n4 ·.val) → v = w := by
    intro v
    induction v with
    | nil => exact fun l _ => (List.length_eq_zero_iff.1 l.symm).symm
    | cons a v ih =>
      rintro (_ | ⟨b, w⟩) l e
      · cases l
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [n4])
      have lt (x : Fq) : x.val < 256 ^ 4 := (ZMod.val_lt x).trans (by norm_num [q])
      have : number (le 4 a.val) = number (le 4 b.val) := congrArg number e1
      rw [Trip.number_le' (lt a), Trip.number_le' (lt b)] at this
      rw [ZMod.val_injective _ this, ih (by simpa using l) e2]
  exact fun {_ _} l e => k l (List.append_inj e (by simp [n4])).2
theorem chains {E : Setting} {Λ r r'} (h : RepliesFit r) (h' : RepliesFit r') (e : E.kd Λ r = E.kd Λ r')
    (n : ¬ E.ChainsCollide Λ r r') : r = r' := by
  have four {x : List (List Fq)} (g : RepliesFit x) : ∃ a b c d, x = [a, b, c, d] :=
    match x, (by simpa using congrArg List.length g : x.length = 4) with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := four h
  obtain ⟨a', b', c', d', rfl⟩ := four h'
  simp only [RepliesFit, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h h'
  have link (k) (hk : k ≤ 4) (g) : (E.input Λ [a, b, c, d] k).2 = (E.input Λ [a', b', c', d'] k).2 :=
    by_contra fun ne => n ⟨k, hk, ne, g⟩
  have cut {U V : Bytes} {x y : List Fq} (u : U.length = 64) (v : V.length = 64) (l : x.length = y.length)
      (g : U ++ code x = V ++ code y) : U = V ∧ x = y := (List.append_inj g (u.trans v.symm)).imp_right (code_inj l)
  have len (p x) : (E.G p x).length = 64 := by simp [Calls.G, Calls.Gat]
  have e4 := List.append_cancel_left (link 4 le_rfl e)
  obtain ⟨e3, rfl⟩ := cut (len ..) (len ..) (h.2.2.2.trans h'.2.2.2.symm) (link 3 (by omega) e4)
  obtain ⟨e2, rfl⟩ := cut (len ..) (len ..) (h.2.2.1.trans h'.2.2.1.symm) (link 2 (by omega) e3)
  obtain ⟨e1, rfl⟩ := cut (len ..) (len ..) (h.2.1.trans h'.2.1.symm) (link 1 (by omega) e2)
  obtain ⟨-, rfl⟩ := cut (len ..) (len ..) (h.1.trans h'.1.symm) (link 0 (by omega) e1)
  rfl

end Restart

open Restart in
theorem restarts_hold : Restarts where
  back _ _ _ _ _ S h := (em _).imp_right (back S (reached S h).1 ((reached S h).2 fun _ _ => id))
  one _ _ _ _ p S h := by
    obtain ⟨i, a⟩ := reached S h
    cases hf : p.final with
    | none => simp [Party.published, hf]
    | some f =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (i.both.1 (by simp [hf]))
      obtain ⟨a1, a2, -⟩ := a (fun _ _ => id) l hl f hf
      simp [Party.published, hf, hl, a1, a2]
  shown C _ u _ p x S h := by
    obtain ⟨i, a⟩ := reached S h
    have calm {q : Party} (e : q.final = p.final) : Calm p q := fun f hf g hg => by
      rw [e, hf] at hg; cases hg; exact ⟨rfl, rfl⟩
    refine ⟨calm ?_, calm ?_, ?_⟩
    · unfold Setting.finish
      split
      · rfl
      · dsimp only
        split_ifs <;> rfl
      · rfl
    · unfold Setting.nameCoordinator
      split_ifs <;> rfl
    rcases source S i x with e | ⟨f', hf', r, hr, on⟩
    · exact .inl (calm e)
    refine or_iff_not_imp_right.2 fun ne f hf g hg => ?_
    obtain rfl : f' = g := Option.some.inj (hf'.symm.trans hg)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (i.both.1 (by simp [Option.mem_def.1 hf]))
    obtain ⟨m, hm, en⟩ := i.ended l hl f hf
    obtain ⟨a1, a2, -⟩ := a (fun _ _ => id) l hl f hf
    have b := on m hm
    obtain rfl := chains en.fit.1 b.1
      (en.fit.2.2.symm.trans (((next S i ⟨x, .inl rfl⟩).kd f hf f' hf').symm.trans b.2.1))
      fun c => ne ⟨m, hm, l, hl, f', hf', r, hr, b, c⟩
    exact ⟨b.2.2.1.trans a1.symm, b.2.2.2.trans a2.symm⟩

end Refine.StatelessKeygen
