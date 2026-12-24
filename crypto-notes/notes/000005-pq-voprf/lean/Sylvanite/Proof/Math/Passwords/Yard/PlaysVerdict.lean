import Sylvanite.Proof.Math.Passwords.Yard.PlaysOwn
/-! Answers to calls of the raid: after the verdict. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

/-- The raid has closed call `n`. -/
structure Shut (n : ℕ) (t t' : Hall K St SK) (op : List Opened) (mk : List Raid.Made) : Prop where
  site : t'.site = { t.site with
    jobs := t.site.jobs.set n none, opened := t.site.opened ++ op, made := t.site.made ++ mk
    tried := t'.site.tried, lost := t'.site.lost, forged := t'.site.forged, failed := t'.site.failed }
  stop : t'.stop = t.stop
  slip : t.slipped → t'.slipped

variable {s : State K St SK} {w : Ways K St} {t t' : Hall K St SK} {job : Account.Job St} {x : Slip} {e : Errand St} {clash : Bool}
  {d₀ : Desk} {n : ℕ}

theorem Shut.base {op mk} (h : Shut n t t' op mk) (en : e.number = some n) {z : Trio K St SK} (hd : z.desk) (zt : z.t = t')
    (hc : Core tenant w t.site) (st : z.d.stored = false ∧ z.d.records = found s job clash) {sl}
    (zw : z.l.2 = { w with made := w.made ++ sl, opened := w.opened + op.length })
    (hm : List.Forall₂ (MadeOk tenant) sl mk) (hp : t.site.pw.isSome) : Base tenant s w t job e clash z := by
  rw [← zt] at h
  refine ⟨hd, ?_, by rw [zw]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_, st, ?_⟩ <;> rw [h.site]
  · rw [zw]
    exact { hc with
      calls := by simpa using hc.calls
      opened := by simpa using hc.opened
      made := List.rel_append hc.made hm
      some := fun _ => hp
      known := fun z c => (hc.known z c).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩ }
  · exact ⟨List.prefix_append .., fun m c y a => by
      rw [List.getElem?_set_ne (fun q => c (by rw [en, q]))]; exact a, fun _ => rfl, List.prefix_append ..⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop} {z : Trio K St SK}

theorem sets_V {p : Waiting St} {k old m resp rogue ran} {r : Except Err Bytes} (f : Fit tenant p)
    (hk : k.length = 32) (hp : t.site.pw.isSome) (hc : Core tenant w t.site) (hd : z.desk) (zt : z.t = t') (zw : z.l.2 = w)
    (st : z.d.stored = false ∧ z.d.records = found s (.set p k old) clash) (hl : resp.length < 2 ^ 23) (gv : gives z.d)
    (h : Shut n t t' [] (r.toOption.toList.map (⟨tenant, p.account, p.record.kref, p.tag, ·, k, rogue⟩)))
    (ev : t'.site.tried = t.site.tried ∧ t'.site.lost = t.site.lost)
    (hr : okP (fun y => ∃ e, Record.read.all y = .ok { p.record with envelope := e }) r) (C) :
    let e : Errand St := ⟨p.account, m, p.record.kref, .set (.inr n) ⟨p.record.kref, p.record.stretch, p.record.handle, k⟩⟩
    V shape rates @win z (gate (.ok resp) >>= fun _ => after C (cutA 2 r) (.set p k old))
      (Way.resumeRaid e (.ok resp) (r.map fun _ => ()) clash)
      (Won tenant s w t (.set p k old) ⟨m, .sets, false⟩ e ran rogue clash)
      (Lost tenant s w t (.set p k old) ⟨m, .sets, false⟩ e ran rogue clash) := by
  intro e
  refine ((gate_V hd _).mono (fun _ _ _ y => y) fun _ _ y => absurd (by simpa [Except.toOption, gv] using hl) y.1).bind ?_
  rintro _ _ z₁ ⟨-, k₁⟩
  have base {z'} (k' : Trio.Calm ⟨z₁.d, (z₁.l.1,
      bump r.isOk (some ⟨p.record.kref, p.record.stretch, p.record.handle, k⟩) z₁.l.2), z₁.t⟩ z') :
      Base tenant s w t (.set p k old) e clash z' ∧ Even t z'.t ∧ z'.t = t' := by
    have zt' : z'.t = t' := k'.t.trans (k₁.t.trans zt)
    refine ⟨h.base rfl k'.desk zt' hc (by rw [k'.d]; dsimp only; rw [k₁.d]; exact st)
      (sl := r.toOption.toList.map fun _ => ⟨p.record.kref, p.record.stretch, p.record.handle, k⟩) ?_ ?_ hp,
      by rw [zt']; exact ⟨ev.1, ev.2, h.stop, h.slip⟩, zt'⟩
    · rw [k'.w, k₁.w, zw]; cases r <;> simp [bump, Except.isOk, Except.toBool, Except.toOption]
    · rcases r with _ | r
      · exact .nil
      · obtain ⟨_, hr⟩ := hr
        exact .cons ⟨rfl, hk, rfl, _, hr, rfl, rfl, rfl, rfl, f.2.1⟩ .nil
  refine ((closed_V k₁.desk (.inr rfl) r _).mono (fun _ _ _ y => y) fun _ _ y =>
    ⟨(base y.1).1.even (base y.1).2.1 (.inl (by simp)), (base y.1).1.idle⟩).bind ?_
  rintro a _ z₂ ⟨rfl, k₂⟩
  obtain ⟨b, v, zt'⟩ := base k₂
  refine V.get (store_V b v (by simp) ⟨⟨tenant, p.account, p.record.kref, p.tag, a, k, rogue⟩, ?_, rfl, rfl, rfl⟩)
  rw [b.core.made.length_eq, zt', h.site]
  simp [Except.toOption]

theorem V.look {p : α} {x} {f : Bytes → β} {Q E} (h : Q p (f z.t.truth) ⟨z.d, z.l, z.t.note x⟩) :
    V shape rates @win z (Pure.pure p) (f <$> Way.ask (.look x)) Q E := Echo.pure h

/-- A check that the raid ran. `ex` is about the key that the layer expects. -/
theorem checks_V {p : Waiting St} {rc rc' new new' m mk nx resp mv st} {rogue : Bool} {r : Except Err Opened}
    (f : Fit tenant p) (nw : Plans (t.site.pw.map Prod.snd) new new' nx mv true st)
    (hp : t.site.pw.isSome) (hc : Core tenant w t.site) (hd : z.desk) (zt : z.t = t') (zw : z.l.2 = w)
    (sd : z.d.stored = false ∧ z.d.records = found s (.check p rc new mv) clash) (hl : resp.length < 2 ^ 23) (gv : gives z.d)
    (h : Shut n t t' (r.map fun o => { o with stale := if st then some p.x else none }).toOption.toList [])
    (tr : t'.site.tried = t.site.tried + if mk = .guess ∧ ¬ blames r then 1 else 0)
    (lo : t'.site.lost = (t.site.lost || (rogue && mk = .named)))
    (hrc : rc = none ↔ rc' = none) (hnil : ∀ b ∈ rc, ∀ b' ∈ rc', b = [] ↔ b' = .inl [])
    (ex : ∀ o b b', r = .ok o → rc = some b → rc' = some b' →
      let x := b'.elim (fun y => (w.stolen.find? fun z => z.1 = p.account ∧ z.2.1 = y).map (·.2.2)) fun i => w.made[i]?.map (·.secret)
      t'.slipped ∨ if mk = .named ∧ (tenant, p.account, b) ∉ t.site.stolen then x = none ∧ t'.site.forged else x = some o.secret)
    (hr : okP (fun o => o.secret.length = 32 ∧ o.account = p.account ∧ o.handle = p.record.handle ∧
      o.stale = if mv then some p.x else none) r) (S) :
    let e : Errand St := ⟨p.account, m, p.record.kref, .check (.inr n) rc' new' mv⟩
    V shape rates @win z (gate (.ok resp) >>= fun _ => after (cutA 1 r) S (.check p rc new mv))
      (Way.resumeRaid e (.ok resp) (r.map fun _ => ()) clash)
      (Won tenant s w t (.check p rc new mv) ⟨m, mk, nx⟩ e true rogue clash)
      (Lost tenant s w t (.check p rc new mv) ⟨m, mk, nx⟩ e true rogue clash) := by
  intro e
  refine ((gate_V hd _).mono (fun _ _ _ y => y) fun _ _ y => absurd (by simpa [Except.toOption, gv] using hl) y.1).bind ?_
  rintro _ _ z₁ ⟨-, k₁⟩
  have base {z'} (k' : Trio.Calm ⟨z₁.d, (z₁.l.1, bump r.isOk none z₁.l.2), z₁.t⟩ z') :
      Base tenant s w t (.check p rc new mv) e clash z' ∧ z'.t = t' ∧
        z'.l.2 = { w with opened := w.opened + r.toOption.toList.length } := by
    have zt' : z'.t = t' := k'.t.trans (k₁.t.trans zt)
    have : z'.l.2 = { w with opened := w.opened + r.toOption.toList.length } := by rw [k'.w, k₁.w, zw]; cases r <;> rfl
    exact ⟨h.base rfl k'.desk zt' hc (by rw [k'.d]; dsimp only; rw [k₁.d]; exact sd) (sl := []) (by rw [this]; cases r <;> simp [Except.toOption, Except.map]) .nil hp,
      zt', this⟩
  have fin {z' out} (b : Base tenant s w t (.check p rc new mv) e clash z') (c : z'.t.site = t'.site)
      (o : out = .error (some .badServer) ↔ r = .error .badServer)
      (ha : Halts t (mk = .named && out.isOk && rc.all fun y => (tenant, p.account, y) ∉ t.site.stolen) z'.t) :
      Ended tenant s w t (.check p rc new mv) ⟨m, mk, nx⟩ e true rogue clash out z' := by
    have bl : blames r ↔ r = .error .badServer := by
      rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [blames]
    exact b.ended (by rw [c, tr]; simp only [bl, ← o, true_and]) (by rw [c, lo]; simp) ha
  have lost {z' y} (b : Base tenant s w t (.check p rc new mv) e clash z') (zt : z'.t = t')
      (o : y = some .badServer ↔ r = .error .badServer) :
      Lost tenant s w t (.check p rc new mv) ⟨m, mk, nx⟩ e true rogue clash y z' :=
    ⟨fin b (by rw [zt]) (by rw [← o, Except.error.injEq])
      (.inr ⟨zt ▸ h.slip, by simp [zt, h.stop, Except.isOk, Except.toBool], by simp [Except.isOk, Except.toBool]⟩), b.idle⟩
  refine ((closed_V k₁.desk (.inl rfl) r none).mono (fun _ _ _ y => y) fun y z' k =>
    lost (base k.1).1 (base k.1).2.1 k.2).bind ?_
  rintro o _ z₂ ⟨rfl, k₂⟩
  obtain ⟨b, zt₂, zw₂⟩ := base k₂
  obtain ⟨o₁, o₂, o₃, o₄⟩ := hr
  rcases rc with _ | rc
  · obtain rfl := hrc.1 rfl
    exact .throw (lost b zt₂ (iff_of_false nofun nofun))
  obtain ⟨rc', rfl⟩ := Option.ne_none_iff_exists'.1 fun q => nomatch hrc.2 q
  have ex := ex o rc rc' rfl rfl rfl
  refine still_V b rfl (hnil _ rfl _ rfl) (V.get ?_) fun _ c => lost b zt₂ (iff_of_false c nofun)
  rw [zw₂]
  dsimp only
  generalize (rc'.elim (fun y => (w.stolen.find? fun z => z.1 = p.account ∧ z.2.1 = y).map (·.2.2))
    fun i => w.made[i]?.map (·.secret)) = xp at ex
  have tu : z₂.t.truth = o.secret := by rw [Hall.truth, zt₂, h.site]; simp [Except.toOption, Except.map]
  refine V.look ⟨fin { b with } (congrArg Hall.site zt₂ :) (iff_of_false nofun nofun) ?_, ?_⟩
  · subst zt₂
    rcases ex with ex | ex
    · exact .inl ex
    refine .inr ⟨h.slip, ?_, ?_⟩ <;> split at ex <;> rename_i q
    · simp [Hall.note, h.stop, ex.1, q, Except.isOk, Except.toBool]
    · have q' : ¬ (mk = .named && true && decide ((tenant, p.account, rc) ∉ t.site.stolen)) := by simpa using q
      simp only [Hall.note, h.stop, ex, tu, Option.elim, if_true, Option.or_none, Except.isOk, Except.toBool, Option.all_some,
        if_neg q']
    · exact fun _ => ex.2
    · intro c; exact absurd (by simpa [Except.isOk, Except.toBool] using c) q
  · rw [tu, List.take_of_length_le o₁.le, show e.account = o.account from o₂.symm]
    refine emits_opened (by show Plans (z₂.t.site.pw.map _) _ _ _ _ _ _; rw [b.share.2.1]; exact nw) o₁ (o₃ ▸ f.1.2.1) b.idle ?_
    rintro rfl rfl
    refine ⟨?_, rfl, b.share.2.1 ▸ hp⟩
    show z₂.t.site.opened[_]? = _
    rw [zt₂, h.site, hc.opened]
    simp [Except.toOption, Except.map, ← show o.stale = some p.x from o₄]

end Sylvanite.Pw.Yard
