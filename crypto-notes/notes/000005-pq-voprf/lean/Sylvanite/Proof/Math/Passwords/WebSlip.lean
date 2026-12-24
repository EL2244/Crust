import Sylvanite.Proof.Math.Passwords.WebSlipBind
import Sylvanite.Proof.Math.Passwords.RaidRuns
/-!
A stored record has a fresh random nonce: enrolments are booked, and a step repeats a stored record only with
small probability. Helpers on the end states and judge of a game.
-/
open ENNReal
namespace Sylvanite.Pw.Web
open Final Final.Model Harden Privacy
open Sylvanite.Comp hiding pure
variable {K St SK α σ : Type} (shape : Bytes → Option Shape) (b : Bool)

private local instance : Raid.Channel := .closed

/-- A call is booked as an enrolment if it is one. -/
def Booked (s : Back K St) : Prop :=
  List.Forall₂ (fun (x : Option (Harden.Job St)) (y : Sides × Bool) => ∀ j ∈ x, j.kind.isLeft = y.2) s.shop.jobs s.jobs

theorem anyP (c : Party K St SK α) : SpP {} (fun _ => True) c 0 :=
  ⟨(Raid.any _).mono fun x _ => by cases x <;> trivial⟩

theorem begin_booked {s : Back K St} (h : Booked s) {c} {first : Web K → Party K St SK (Bytes × Harden.Job St)} {en}
    (hf : ∀ w, SpP {} (·.2.kind.isLeft = en) (first w) 0) (v) :
    Sp {} (fun o => Booked { s with shop := o.2, jobs := s.jobs ++ [(v, en)] }) (s.shop.begin c first) 0 :=
  SP.map (m := 0) (n := 0) (SpP.run ((anyP _).zb fun w _ => hf w)) fun r e =>
    List.rel_append h (.cons (by rcases r with _ | r; exacts [nofun, by rintro _ ⟨⟩; exact e]) .nil)

theorem back_keeps (q) {s : Back K St} (h : Booked s) : Sp {} (fun o => Booked o.2 ∧ o.2.stored.length ≤ s.stored.length + 1 ∧
    ((∀ j r, q ≠ .finish j r) → o.2.stored = s.stored)) (Back.step shape b q s : Hon K St SK _) 0 := by
  have z := Nat.le_add_right s.stored.length 1
  have p {β} (x : β) : Sp (K := K) (St := St) (SK := SK) {} (fun o : β × Back K St => Booked o.2 ∧ o.2.stored.length ≤ s.stored.length + 1 ∧
    ((∀ j r, q ≠ .finish j r) → o.2.stored = s.stored)) (pure (x, s)) 0 := ⟨h, z, fun _ => rfl⟩
  rcases q with _ | _ | ⟨c, i | a, pw⟩ | ⟨c, i⟩ | ⟨j, r⟩ <;> simp only [Back.step, Back.begin, Shop.step]
  · exact SP.map (m := 0) (n := 0) (SP.map (m := 0) (n := 0) (Raid.any _) (T := fun o : Bool × Shop K St => o.2.jobs = s.shop.jobs) fun _ _ => rfl) fun _ e =>
      ⟨by unfold Booked; exact e ▸ h, z, fun _ => rfl⟩
  · split
    · exact p _
    · refine SP.map (m := 0) (n := 0) (begin_booked h (en := true) (fun _ => ?_) _) fun _ e => ⟨e, z, fun _ => rfl⟩
      exact SpP.zb (anyP _) fun _ _ => SpP.zb (anyP _) fun _ _ => .pure' rfl
  · split
    · split
      · exact p _
      · refine SP.map (m := 0) (n := 0) (begin_booked h (en := false) (fun _ => ?_) _) fun _ e => ⟨e, z, fun _ => rfl⟩
        exact SpP.zb (anyP _) fun _ _ => .pure' rfl
    · exact p _
  · split
    · exact p _
    · refine SP.map (m := 0) (n := 0) (begin_booked (s := { s with unknown := a :: s.unknown }) h (en := false) (fun _ => ?_) _)
        fun _ e => ⟨e, z, fun _ => rfl⟩
      exact SpP.zb (anyP _) fun _ _ => .pure' rfl
  · cases s.opened[i]?
    · exact p _
    · refine SP.map (m := 0) (n := 0) (begin_booked h (en := true) (fun _ => ?_) _) fun _ e => ⟨e, z, fun _ => rfl⟩
      exact SpP.zb (anyP _) fun _ _ => SpP.zb (anyP _) fun _ _ => .pure' rfl
  · have k : List.Forall₂ (fun (x : Option (Harden.Job St)) (y : Sides × Bool) => ∀ j ∈ x, j.kind.isLeft = y.2)
        (s.shop.jobs.set j none) s.jobs := by
      refine List.forall₂_iff_get.2 ⟨by simpa using h.length_eq, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_set]
      split
      · nofun
      · exact h.get (by simpa using h₁) h₂
    refine SP.map (m := 0) (n := 0) (P := fun o : Except Err Bytes × Shop K St =>
      o.2.jobs = s.shop.jobs ∨ o.2.jobs = s.shop.jobs.set j none) ?_ fun ⟨o, x⟩ e => ?_
    · split
      · exact .inl rfl
      · exact (Raid.any _).map fun _ _ => .inr rfl
      · exact (Raid.any _).map fun r _ => by cases r <;> exact .inr rfl
    · have : List.Forall₂ (fun (x : Option (Harden.Job St)) (y : Sides × Bool) => ∀ j ∈ x, j.kind.isLeft = y.2) x.jobs s.jobs :=
        e.elim (· ▸ h) (· ▸ k)
      rcases o with _ | _ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> exact ⟨this, by simp, fun e => (e _ _ rfl).elim⟩

theorem pr_mem (f : Bytes → Bytes) (l : List Bytes) :
    Pr (bytes 32) (fun n => ∃ r ∈ l, n = f r) ≤ l.length * (1 / 2 ^ 256) := by
  induction l with
  | nil => simp [Pr_false]
  | cons t l ih =>
    refine (Pr_mono _ (F := fun n => n = f t ∨ ∃ r ∈ l, n = f r) fun h _ => by simp).trans ((Pr_or ..).trans ?_)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ih (pr_bytes 32 _)

variable {h : ∀ q : Call K St SK, σ → PMF (q.Ans × σ)} (hr : ∀ n t, h (.rand n) t = (bytes n).map (·, t))
include hr

theorem enrolled_new (p : Waiting St) (x resp) (l : List Bytes) (t) :
    Pr ((enrolled p x resp : Party K St SK _).exec h t) (fun o => ∃ r, o.1 = .ok r ∧ r ∈ l) ≤ l.length * (1 / 2 ^ 256) := by
  classical
  refine Raid.exec_bind_le (fun k t => ?_) t
  rcases hk : put8 p.record.kref with _ | f
  · exact Raid.exec_bind_le (fun _ t => (pr_eq_zero (by simp [Record.bytes, hk, Bind.bind, Except.bind])).trans_le zero_le) t
  let pre := 1 :: f ++ p.record.handle ++ p.record.stretch.bytes
  simp only [enclose, Pw.rand, bind_assoc, pure_bind]
  rw [exec_bind, exec_call, hr, PMF.map_comp, PMF.bind_map, pr_bind_ex]
  refine le_trans (ex_mono _ fun n hn => ?_) ((pr_eq_ex ..).ge.trans (pr_mem (fun r => (r.drop pre.length).take 32) l))
  split_ifs with e
  · exact Pr_le_one ..
  refine Raid.exec_bind_le (fun m t => Raid.exec_bind_le (fun g t => (pr_eq_zero ?_).le) t) _
  simp only [exec_lift, Record.bytes, hk, PMF.mem_support_pure_iff]
  rintro _ rfl ⟨r, ⟨⟩, hl⟩
  refine e ⟨_, hl, ?_⟩
  show n = ((pre ++ (n ++ m ++ g)).drop pre.length).take 32
  rw [List.drop_left, List.append_assoc, List.take_left' (length_bytes hn)]

theorem back_new (q) {s : Back K St} (hb : Booked s) (hn : (s.stored.map (·.1)).Nodup) (t) :
    Pr ((Back.step shape b q s).run h t) (fun o => ¬ (o.1.2.stored.map (·.1)).Nodup) ≤ s.stored.length * (1 / 2 ^ 256) := by
  by_cases hq : ∀ j r, q ≠ .finish j r
  · refine (pr_eq_zero fun o ho e => e ?_).trans_le zero_le
    rw [(SP.run (back_keeps shape b q hb) (Raid.fits hr) t o ho).2.2 hq]; exact hn
  simp only [not_forall, not_not] at hq
  obtain ⟨j, resp, rfl⟩ := hq
  simp only [Back.step, Shop.step, Comp.run_map, Pr_map]
  rcases e : s.shop.jobs[j]?.join with _ | ⟨p, pw, x | ⟨_, _⟩⟩ <;> dsimp only
  · exact (pr_eq_zero (by simpa using hn)).trans_le zero_le
  · rw [Comp.run_map, Pr_map, ← List.length_map (f := Prod.fst)]
    refine (Pr_mono _ fun ⟨o, _⟩ _ g => ?_).trans (enrolled_new hr p x resp (s.stored.map (·.1)) t)
    rcases o with _ | r
    · exact absurd hn g
    refine ⟨r, rfl, ?_⟩
    revert g
    rcases s.jobs[j]? with _ | ⟨_, _ | _⟩
    · exact absurd hn
    · exact absurd hn
    · intro g
      by_contra c
      exact g (by simpa [List.nodup_append, hn] using fun a b m (e : a = r) => c (List.mem_map.2 ⟨(a, b), m, e⟩))
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 e)
    have lt' := hb.length_eq ▸ lt
    have := hb.get lt lt' _ e
    rw [Comp.run_map, Pr_map, List.getElem?_eq_getElem lt']
    refine (pr_eq_zero fun ⟨o, _⟩ _ g => g ?_).trans_le zero_le
    simp only [List.get_eq_getElem] at this
    generalize s.jobs[j] = y at this
    obtain ⟨_, y⟩ := y
    obtain rfl : false = y := this
    cases o <;> exact hn

omit hr
variable {Leak : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}

noncomputable def ends {G α} {RG : G → Type} (g : Game G RG α) (A : Adv M Leak G RG α) : PMF (g.σ S.CK S.St S.SK) :=
  M.run (do
    let s ← hon (g.init.sim (world S hard) [])
    (fun o => o.2.1) <$> A.sim (g.handle S hard) s)

theorem play_judge {G α β} {RG : G → Type} (g : Game G RG α) (j : ∀ {K St SK}, g.σ K St SK → Bool) (f : α → β)
    (A : Adv M Leak G RG α) : ({ g with judge := fun _ => j } : Game G RG β).play S hard (f <$> A) true =
      Pr (ends S hard g A) fun o => j o = true := by
  have e : ({ g with judge := fun _ => j } : Game G RG β).handle (M := M) S hard = g.handle S hard := by
    funext q s; rcases q with _ | _ | _ <;> rfl
  rw [← Pr_map (E := (· = true)) (f := j), ends, ← run_map', pr_true_eq, Game.play_eq, e]
  simp only [sim_map, map_bind, Functor.map_map]

end Sylvanite.Pw.Web
