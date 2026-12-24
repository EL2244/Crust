import MoulinHelped.Threshold.Proof.Back
import Common.Threshold.Abort
/-! # Each step of a party keeps the facts on records that the network reads -/
open Common.Threshold MoulinHelped.Approvals MoulinHelped.ByteMove.Tie MoulinHelped.Lineage
open MoulinMajority
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.ByteMove.Tie
open MoulinHelped.Approvals (Does pubs Flew)
open MoulinHelped.Lineage (Wet Calm)
open MoulinHelped.Linking.Keep (rid_cons)
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : Log (scheme G)} {st : Party G → Machine G}

theorem reply_quiet {e r p y} (d : Does o (.reply e r p) z y z') (n : ∀ a ∈ z.1.runs[e]?, a.wait = none) : y = .quiet := by
  have h : z.1.hears e r p = none := by
    rcases hh : z.1.hears e r p with _ | y
    · rfl
    rcases ha : z.1.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    · simp [World.hears, ha, Run.take, n a ha] at hh
  exact Core.does_at (x := .reply e r p) (U := fun r => r.1.1 = Response.quiet) d (by rw [answer_reply_none _ _ _ h]; exact at_pure rfl)
theorem Full.trans (hG : G.Ok) (J : Inv w st z) (F : Full w st z) {i n x r} (new : x.isLeft → ∀ u, (n, u) ∉ st i)
    (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty)
    (right : ¬ x.isLeft → ∀ c d, r.2 ≠ (n, .late c d false) :: st i) (short : ∀ e, r.2 = (n, .short e) :: st i → e = (late z).length)
    (T : Trans o i n (st i) z x r z') : Full (w.add (.step i n x r.1.1 r.1.2)) (update st i r.2) z' := by
  have kept {z' : GameState G} (e : late z' = late z) (i) (n : ℕ) (m' : Machine G) (k : ℕ) (j d) (u : (late z')[k]? = some (j, d)) :
      (∃ d₀, (late z)[k]? = some (j, d₀) ∧ (ByteMove.Tie.Plain d → ByteMove.Tie.Plain d₀)) ∨
        j = i ∧ (∃ d' b, List.lookup n m' = some (Run.late k d' b) ∧ (ByteMove.Tie.Plain d → b = true)) ∨
          ¬ ByteMove.Tie.Plain d ∧ ∀ a ∈ z'.2.runs[k]?, a.wait = none := .inl ⟨d, e ▸ u, id⟩
  have still {z' : GameState G} (e : z'.2 = z.2) : Lineage.Calm (fun _ => False) z.2 z'.2 := by rw [e]; exact .refl ..
  have held {z' : GameState G} (e : late z' = late z) (k : ℕ) (j d) (u : (late z)[k]? = some (j, d)) :
      ∃ d', (late z')[k]? = some (j, d') := ⟨d, e ▸ u⟩
  have grown {z' : GameState G} {b} (e : late z' = late z ++ [b]) (k : ℕ) (j d) (u : (late z)[k]? = some (j, d)) :
      ∃ d', (late z')[k]? = some (j, d') := ⟨d, e ▸ get_append u⟩
  have moved {z' : GameState G} {e : ℕ} {j₀ d₀ d₁} (a : (late z)[e]? = some (j₀, d₀)) (s : late z' = (late z).set e (j₀, d₁))
      (k : ℕ) (j d) (u : (late z)[k]? = some (j, d)) : ∃ d', (late z')[k]? = some (j, d') := by
    by_cases q : e = k
    · subst q; cases a.symm.trans u; exact ⟨_, by rw [s, List.getElem?_set_self (get_lt a)]⟩
    · exact ⟨d, by rw [s, List.getElem?_set_ne q, u]⟩
  have same {y l} : Full (w.add (.step i n x y l)) (update st i (st i)) z :=
    F.next F.wet (List.Subset.refl _) (still rfl) (held rfl) nofun (fun _ _ => .inl) (fun k b v _ => .inr ⟨v, fun _ _ => .inl⟩) (kept rfl _ _ _)
      (fun _ _ _ => .inl) fair
  have ends {c d y l} (lk : (st i).lookup n = some (.early c d)) (mv : z'.2 = z.2)
      (runs : ∀ (k : ℕ) b, z'.1.runs[k]? = some b → b.wait.isSome → k ≠ c ∧ z.1.runs[k]? = some b) :
      Full (w.add (.step i n x y l)) (update st i ((n, .over) :: st i)) z' := by
    refine F.next (mv ▸ F.wet) (List.subset_cons_self _ _) (still mv) (held (late_same mv)) nofun (fun n' u v => ?_) (fun k b v w' => ?_)
      (kept (late_same mv) _ _ _) (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
    · by_cases k : n' = n
      exacts [.inr ⟨k, .inl ⟨_, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
    · obtain ⟨ne, u'⟩ := runs k b v w'
      exact .inr ⟨u', fun _ _ v => .inr fun s => ne (Run.early.inj (Option.some.inj ((s ▸ v).symm.trans lk))).1⟩
  cases T with
  | idle => exact same
  | begin t y _ d =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.start i t) trivial J.core d
    by_cases f : Flew y
    swap; · cases start_idle d f; simp only [if_neg (mt sent_iff.1 f)]; exact same
    simp only [if_pos (sent_iff.2 f), show (early z).length = z.1.runs.length from List.length_map _]
    obtain ⟨e₂, mv⟩ := mv
    obtain ⟨-, e₁, ok, hj⟩ := mv.resolve_left fun u => u.1 f
    replace new := new rfl
    refine F.next (e₂ ▸ F.wet) (List.subset_cons_self _ _) (still e₂) (held (late_same e₂)) nofun
      (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v))) (fun k a u _ => ?_) (kept (late_same e₂) _ _ _)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
    · have old (v : z.1.runs[k]? = some a) : z.1.runs[k]? = some a ∧ (a.party = i → ∀ u, (st i).lookup n = some u →
          List.lookup n ((n, Run.early z.1.runs.length ⟨t, []⟩) :: st i) = some u ∨ u ≠ .early k a.transcript) :=
        ⟨v, fun _ _ v => (new _ (lookup_mem v)).elim⟩
      rcases start_runs d with v | ⟨b, v⟩
      · exact .inr (old (v ▸ u))
      rcases get_last (v ▸ u) with ⟨rfl, rfl⟩ | u'
      swap; · exact .inr (old u')
      have := early_at u
      rw [e₁, show z.1.runs.length = (early z).length by simp [early], List.getElem?_concat_length] at this
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj (Option.some.inj this)
      exact .inl ⟨u₁.symm, by simp [← u₂]⟩
  | stop e d y _ lk dn =>
    obtain ⟨-, mv, -⟩ := Lineage.step hG o (.abort e) trivial J.core dn
    refine ends lk mv.2 fun k b v w' => ?_
    obtain ⟨u, none⟩ | ⟨a, ha, u⟩ := stop_runs dn
    · subst u; exact ⟨fun e => (by rw [e, none] at v; cases v), v⟩
    rw [u] at v
    rcases get_set v with ⟨-, rfl⟩ | u'
    exacts [(nomatch w'), u']
  | late e d' b r p y _ key rel lk q d hk hr =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.online (.next e r p)) q J.core d
    obtain u | ⟨j, d₀, a₀, e₁, -⟩ := mv.2
    · cases u.2; exact same
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine F.next (wet_next d q F.wet) (List.Subset.refl _) (calm_next d) (moved a₀ e₁) nofun (fun _ _ => .inl) (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ => .inl⟩)
      (fun k j' d' u => .inl ?_) (fun _ _ _ => .inl) fair
    rcases get_set (e₁ ▸ u) with ⟨rfl, s⟩ | ⟨-, u'⟩
    · cases s; exact ⟨d₀, a₀, fun pl x m => pl x (List.mem_cons_of_mem _ m)⟩
    · exact ⟨_, u', id⟩
  | wave _ msg sid ts n₀ e d₃ y _ mem rid who d =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.online (.sign e ts msg)) trivial J.core d
    obtain u | ⟨f, j, d₀, a₀, bt, e₁, -⟩ := mv.2.2
    · cases u.2; simp only [if_neg (mt sent_iff.1 u.1)]; exact same
    simp only [if_pos (sent_iff.2 f)] at right ⊢
    obtain ⟨ne, -⟩ := wave_ready d f
    obtain ⟨⟨d₂, a₂, -⟩, -⟩ := J.second _ _ _ _ _ mem
    cases a₀.symm.trans a₂
    replace new := new (by_contra fun u => right u _ _ rfl)
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine F.next (wet_wave d F.wet) (List.subset_cons_self _ _) (calm_wave d) (grown e₁) nofun (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v)))
      (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ v => (new _ (lookup_mem v)).elim⟩) (fun k j' d' u => ?_)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
    rcases get_last (e₁ ▸ u) with ⟨rfl, s⟩ | u'
    · cases s; exact .inr (.inl ⟨rfl, d₃, false, by simp, fun pl => (ne (pl _ List.mem_cons_self)).elim⟩)
    · exact .inl ⟨_, u', id⟩
  | opening S key K msg sid ts n₀ e d₃ mem rid task =>
    replace new := new rfl
    exact F.next F.wet (List.subset_cons_self _ _) (still rfl) (held rfl) nofun
      (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v))) (fun k b v _ => .inr ⟨v, fun _ _ v => (new _ (lookup_mem v)).elim⟩)
      (kept rfl _ _ _) (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
  | brief e d₃ ts msg v y _ e' lk d =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.online (.fastSign e ts msg v)) trivial J.core d
    have old (m' : Run G) (n' u) (v : (st i).lookup n' = some u) : List.lookup n' ((n, m') :: st i) = some u ∨
        n' = n ∧ ((∃ c d, u = .early c d) ∨ ∃ c d ts m, u = .opening c d ts m) := by
      by_cases k : n' = n
      exacts [.inr ⟨k, .inr ⟨_, _, _, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    obtain u | ⟨f, j, d₀, a₀, bt, e₁, -⟩ := mv.2.2
    · cases u.2; simp only [if_neg (mt sent_iff.1 u.1)]
      exact F.next F.wet (List.subset_cons_self _ _) (still rfl) (held rfl) nofun (old _)
        (fun k b v _ => .inr ⟨v, fun _ _ v => .inr fun s => nomatch (s ▸ v).symm.trans lk⟩) (kept rfl _ _ _)
        (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
    simp only [if_pos (sent_iff.2 f)] at short ⊢
    cases short _ rfl
    obtain ⟨ne, -⟩ := brief_ready d f
    obtain ⟨⟨d₂, a₂, -⟩, -⟩ := J.opening _ _ _ _ _ _ (lookup_mem lk)
    cases a₀.symm.trans a₂
    obtain ⟨wet, calm, idle⟩ := brief_form d F.wet
    have len : (late z).length = z.2.runs.length := List.length_map _
    refine F.next wet (List.subset_cons_self _ _) calm (grown e₁) (fun k u => ⟨⟨d₀.task, { request := (ts, msg), fast := true } :: d₀.past⟩,
        by rw [u, ← len, e₁]; simp, by rw [u, len]; simp⟩)
      (old _) (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ v => .inr fun s => nomatch (s ▸ v).symm.trans lk⟩) (fun k j' d' u => ?_)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fair
    rcases get_last (e₁ ▸ u) with ⟨rfl, s⟩ | u'
    · cases s; exact .inr (.inr ⟨fun pl => ne (pl _ List.mem_cons_self), len ▸ idle⟩)
    · exact .inl ⟨_, u', id⟩
  | onward e r v y _ rel q d hr =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.online (.fastNext e r v)) q J.core d
    obtain u | ⟨mem, wet, calm⟩ := onward_form d J.core.sane q F.wet
    · cases u; exact same
    obtain u | ⟨j, d₀, a₀, -, e₁, -⟩ := mv.2.2
    · cases u.2; exact same
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine F.next wet (List.Subset.refl _) calm (moved a₀ e₁) nofun (fun _ _ => .inl)
      (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ => .inl⟩) (fun k j' d' u => .inl ?_) (fun _ _ _ => .inl) fair
    rcases get_set (e₁ ▸ u) with ⟨rfl, s⟩ | ⟨-, u'⟩
    · cases s; exact ⟨d₀, a₀, fun pl x m => pl x (List.mem_cons_of_mem _ m)⟩
    · exact ⟨_, u', id⟩
  | early e d₀ r p y _ lk q d =>
    obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o (.reply e r p) q J.core d
    obtain ⟨a, ha, ea⟩ : ∃ a, z.1.runs[e]? = some a ∧ (a.party, a.transcript) = (i, d₀) := by
      simpa only [early, List.getElem?_map, Option.map_eq_some_iff] using (J.first _ _ _ _ lk).1
    cases ea
    rcases wt : a.wait with _ | k₀
    · cases reply_idle d fun b hb => by cases ha.symm.trans hb; exact wt
      simp only [lt_irrefl, if_false, if_neg (mt sent_iff.1 (reply_quiet d (fun b hb => by cases ha.symm.trans hb; exact wt) ▸ Core.not_flew_quiet))]
      exact ends lk rfl fun k b v w' => ⟨fun e => (by rw [e, ha] at v; cases v; rw [wt] at w'; cases w'), v⟩
    replace wt : a.wait.isSome := by rw [wt]; rfl
    obtain ⟨E, ok, hj⟩ := J.core.sane.early a (List.mem_of_getElem? ha)
    obtain ⟨a', er, fl⟩ := reply_runs d E ha wt
    refine F.next (wet_reply d q J.core.sane.plain.1 F.wet)
      (List.subset_cons_self _ _) (calm_reply d) (fun k j d' u => ?_) nofun (fun n' u v => ?_) (fun k b u w' => ?_) (fun k j d' u => ?_)
      (fun n₁ k d' u => ?_) fair
    · rcases mv with v | ⟨_, _, -, -, v | ⟨-, -, v, -⟩⟩
      exacts [held (late_same v.2.2) _ _ _ u, held (late_same v.1) _ _ _ u, grown v _ _ _ u]
    · by_cases k : n' = n
      exacts [.inr ⟨k, .inl ⟨_, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
    · rcases get_set (er ▸ u) with ⟨rfl, rfl⟩ | ⟨ne, u'⟩
      swap; · exact .inr ⟨u', fun _ _ v => .inr fun s => ne (Run.early.inj (Option.some.inj ((s ▸ v).symm.trans lk))).1⟩
      obtain ⟨f, e₂⟩ := fl w'
      obtain ⟨j, d₁, a₁, e₁, -⟩ := mv.resolve_left fun v => v.1 f
      cases (early_at ha).symm.trans a₁
      have := early_at u
      rw [e₁, List.getElem?_set_self (get_lt a₁)] at this
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj (Option.some.inj this)
      exact .inl ⟨u₁.symm, by simp [late_same e₂, sent_iff.2 f, ← u₂]⟩
    · rcases mv with v | ⟨j₁, d₁, a₁, -, v | ⟨-, -, v, -⟩⟩
      · exact kept (late_same v.2.2) _ _ _ _ _ _ u
      · exact kept (late_same v.1) _ _ _ _ _ _ u
      cases (early_at ha).symm.trans a₁
      rcases get_last (v ▸ u) with ⟨rfl, s⟩ | u'
      · cases s; exact .inr (.inl ⟨rfl, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit, true, by simp [v], fun _ => rfl⟩)
      · exact .inl ⟨_, u', id⟩
    · refine (List.mem_cons.1 u).symm.imp_right fun v n₂ k' d₂ m s => ?_
      rcases List.mem_cons.1 m with v' | m
      · cases v.trans v'.symm; rfl
      split_ifs at v <;> cases v
      obtain ⟨⟨d₃, at₃, -, r₃⟩, -⟩ := J.second _ _ _ _ _ m
      obtain ⟨b, mb, eb⟩ := List.mem_map.1 (List.mem_of_getElem? at₃)
      obtain ⟨-, -, -, I, hI, e', a₁, v₁, v₂, v₃⟩ := J.core.sane.late b mb
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj eb
      rename_i lt
      obtain ⟨j₁, d₁, a₂, e₁, v⟩ := mv.resolve_left fun v => by rw [late_same v.2.2] at lt; exact lt_irrefl _ lt
      cases (early_at ha).symm.trans a₂
      obtain ⟨-, -, v, -⟩ := v.resolve_left fun v => by rw [late_same v.1] at lt; exact lt_irrefl _ lt
      obtain ⟨b', mb', eb'⟩ := List.mem_map.1 (show (a.party, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit) ∈ late z' by rw [v]; simp)
      obtain ⟨w₁, w₂⟩ := Prod.mk.inj eb'
      have seat := (mem_sdiff.1 (core.sane.late b' mb').2.2.1).1
      rw [w₁, w₂] at seat
      have ha' : z'.1.runs[e]? = some a' := by rw [er, List.getElem?_set_self (get_lt ha)]
      have := early_at ha'
      rw [e₁, List.getElem?_set_self (get_lt a₂)] at this
      obtain ⟨x₁, x₂⟩ := Prod.mk.inj (Option.some.inj this)
      obtain ⟨I₀, h₀⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := by
        unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]; exact ⟨_, rfl⟩
      obtain ⟨I₁, h₁, eI⟩ := rid_after h₀ seat
      cases (Option.mem_def.1 h₁).symm.trans (s.trans (r₃.symm.trans (u₂ ▸ hI)))
      cases (eI.trans (x₁ ▸ core.sane.own e a' ha' I₀ (x₂ ▸ h₀))).symm.trans (u₁ ▸ v₁)
      cases ha.symm.trans v₂
      rw [v₃] at wt; cases wt

/-- Each stored share was noted in a run that made it, and no party notes an erasure. -/
structure Held (w : Log (scheme G)) (z : GameState G) : Prop where
  holds : ∀ x ∈ pubs z, w.Holds (holding G x.2) x.1
  kept : ∀ i n h, ¬ w.Noted i n (.erased h)
theorem Grown.holds {w'} (g : Grown w w') {h c} (u : w.Holds h c) : w'.Holds h c :=
  u.imp id fun ⟨j, e, n, aux, s, t⟩ => ⟨j, e, n, aux, s.imp g.started fun ⟨h', s⟩ => ⟨h', g.started s⟩, g.noted t⟩
theorem Held.trans (hG : G.Ok) (J : Inv w st z) (H : Held w z) {i n x r} (T : Trans o i n (st i) z x r z') :
    Held (w.add (.step i n x r.1.1 r.1.2)) z' := by
  have g {x y l} : Grown w (w.add (.step i n x y l)) := grown_add ..
  have same {x y} (e : pubs z' = pubs z) : Held (w.add (.step i n x y [])) z' :=
    ⟨fun a m => g.holds (H.holds a (e ▸ m)), fun j n' h ⟨_, _, _, m, u⟩ => (List.mem_cons.1 m).elim (fun v => by cases v; cases u)
      fun m => H.kept j n' h ⟨_, _, _, m, u⟩⟩
  cases T with
  | idle => exact same rfl
  | begin t y _ d => exact same (pubs_same (Lineage.step hG o (.start i t) trivial J.core d).2.1.1)
  | stop c d y _ e dn => exact same (pubs_same (Lineage.step hG o (.abort c) trivial J.core dn).2.1.2)
  | wave _ msg sid ts n₀ c d y _ mem rid who dn => exact same (Lineage.step hG o (.online (.sign c ts msg)) trivial J.core dn).2.1.2.1
  | opening => exact same rfl
  | brief c d ts msg v y _ e lk dn => exact same (Lineage.step hG o (.online (.fastSign c ts msg v)) trivial J.core dn).2.1.2.1
  | onward c r v y _ rel pl dn hr =>
    have e := (Lineage.step hG o (.online (.fastNext c r v)) pl J.core dn).2.1.2.1
    exact ⟨fun a m => g.holds (H.holds a (e ▸ m)), fun j n' h ⟨_, _, _, m, u⟩ => (List.mem_cons.1 m).elim (fun v => by cases v; cases hr _ u)
      fun m => H.kept j n' h ⟨_, _, _, m, u⟩⟩
  | early c d r p y _ e pl dn =>
    rcases (Lineage.step hG o (.reply c r p) pl J.core dn).2.1 with ⟨-, -, e₂⟩ | ⟨_, _, -, -, ⟨e₂, -⟩ | ⟨-, -, -, e₃, -⟩⟩
    exacts [same (pubs_same e₂), same (pubs_same e₂), same e₃]
  | late c d b r p y _ key rel e pl dn hk hr =>
    obtain ⟨core, ⟨e₀, mv⟩, nx, sub⟩ := Lineage.step hG o (.online (.next c r p)) pl J.core dn
    obtain ⟨⟨d₀, at₀, t₀, r₀⟩, st₀⟩ := J.second _ _ _ _ _ (lookup_mem e)
    refine ⟨fun a m => ?_, fun j n' h ⟨_, _, _, m, u⟩ => (List.mem_cons.1 m).elim (fun v => ?_) fun m => H.kept j n' h ⟨_, _, _, m, u⟩⟩
    swap
    · cases v
      rcases List.mem_append.1 u with u | u
      · obtain ⟨_, -, v⟩ := List.mem_map.1 u; cases v
      · cases hr _ u
    rcases mv with ⟨-, rfl⟩ | ⟨j, d₁, a₁, e₁, fr, pb⟩
    · exact g.holds (H.holds a m)
    cases at₀.symm.trans a₁
    split_ifs at pb
    swap; · exact g.holds (H.holds a (pb ▸ m))
    obtain ⟨a', pa, -⟩ := pb
    rcases List.mem_cons.1 (pa ▸ m) with rfl | m
    swap; · exact g.holds (H.holds a m)
    have at₁ : (late z')[c]? = some (i, ⟨d₀.task, r :: d₀.past⟩) := by rw [e₁, List.getElem?_set_self (get_lt at₀)]
    have ek : key = some a' := by rw [hk, pa, if_pos (by simp)]; rfl
    obtain v | ⟨_, ⟨⟩, b', a'', hb, kb, sto, num⟩ := nx.new
    · exact absurd (congrArg List.length (pa.symm.trans v)) (by simp [pubs, Approvals.Core.keys])
    cases (List.cons.inj (pa.symm.trans kb)).1
    have eb : b'.transcript = ⟨d₀.task, r :: d₀.past⟩ := by
      have : (late z')[c]? = some (b'.party, b'.transcript) := by simp [late, hb]
      exact (Prod.mk.inj (Option.some.inj (this.symm.trans at₁))).2
    have tz : d₀.task.attempts = 0 := by have := stores_tries sto.puts.1; rwa [eb] at this
    have started := st₀ (t₀ ▸ tz); rw [← t₀] at started
    obtain ⟨-, -, -, -, shape⟩ := num; rw [eb] at shape
    have noted : (w.add (.step b'.party n (.inr (.reply r p)) (y, key) (key.toList.map (fun k => .key (holding G k).key) ++ rel))).Noted b'.party n
        (.key (holding G a').key) := ⟨_, _, _, List.mem_cons_self, by rw [ek]; exact List.mem_append_left _ List.mem_cons_self⟩
    rcases ht : d₀.task with ρ | _ | ⟨S, old, ρ⟩ <;> simp only [ht] at shape
    · rw [ht, ← shape.2] at started
      exact .inr ⟨_, rfl, n, _, .inl (g.started started), noted⟩
    · rw [ht] at started
      exact .inr ⟨_, rfl, n, _, .inr ⟨_, by rw [shape]; exact g.started started⟩, noted⟩
end MoulinHelped.Threshold
