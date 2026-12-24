import Sylvanite.Spec.Code.Pw.WebProbe
import Sylvanite.Spec.Passwords.WebProbeCode
import Sylvanite.Proof.Impl.Pw.Porter
import Sylvanite.Proof.Impl.Pw.WebJoined
import Sylvanite.Proof.Math.Passwords.WebProbeCost
/-! The game of WebProbeCode follows the game of WebProbe. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.ProbePlay
open Sylvanite.Pw Sylvanite.Pw.Probe HardenPlay AccountPlay
open Web (Desk Act)
open WebPlay (flaky ledger Shelf Lim answerC okDesk ShelfWf ev desk desk_start errV_errC clip_small)

variable {η K St SK : Type}

structure Wf (s : Box K St) : Prop where
  decoy : s.decoy.length < 2 ^ 20
  keys : ∀ k ∈ s.keys, k.1.length < 2 ^ 20
  records : ∀ a, ∀ x ∈ s.records a, Small x.val
  jobs : ∀ j, some j ∈ s.jobs → ErrandWf j
  renewals : ∀ j, some j ∈ s.renewals → RenewalWf j

abbrev After (a : Out × Box K St) (b : Out × Probe.Box K St) : Prop := a.1 = b.1 ∧ b.2 = a.2.view ∧ Wf a.2

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

theorem run_agrees {c d} {s : Box K St} (hc : okCfg c) (hd : okDesk d) (hs : Wf s) {x} {p : Harden.Web K → Act K St SK (Account.Next St)}
    (hx : ∀ w v, WebIs w v → ∀ h l r, ShelfWf r → WP.spec (x h w l r) fun (y, h', l', r') =>
      ev H.ans (p v) (desk h.2 l r) h.1 = some ((nextV y, desk h'.2 l' r'), h'.1) ∧ NextWf y ∧ ShelfWf r') :
    Agrees H.ans After (s.run c d x) (s.view.run c d p) := by
  have hc' : okCfg { c with decoy := s.decoy } :=
    ⟨List.forall_mem_cons.2 ⟨hc.1 _ (.head _), List.forall_mem_singleton.2 hs.decoy⟩, hc.2⟩
  refine Agrees.bind (web_agrees H hc' hs.keys) ?_
  rintro (_ | w) (_ | v) z
  · exact .pure ⟨rfl, rfl, hs⟩
  · exact z.elim
  · exact z.elim
  intro h
  obtain ⟨⟨y, h', l', r'⟩, e, g, k, k'⟩ := WP.spec_imp_exists (hx w v z (h, d.faults) _ ⟨d.get, d.swap, s.records, false⟩ hs.records)
  rw [desk_start hd] at g
  refine ⟨_, _, h'.1, by simp only [e, Code.value_ok, Option.map_some]; rfl,
    (exec_map ..).trans (congrArg (Option.map _) g), ?_⟩
  have more {α} {P : α → Prop} {l : List (Option α)} {j} (x : ∀ j, some j ∈ l → P j) (y : P j) (i) (hi : some i ∈ l ++ [some j]) : P i := by
    rcases List.mem_append.1 hi with hi | hi
    exacts [x i hi, by cases List.mem_singleton.1 hi; exact y]
  rcases y with ⟨m, j⟩ | n | (_ | _) | _
  · exact ⟨rfl, by simp [Box.view, Box.after, nextV, desk], { hs with records := k', jobs := more hs.jobs k.1 }⟩
  · exact ⟨rfl, by simp [Box.view, Box.after, nextV, desk], { hs with records := k', renewals := more hs.renewals k }⟩
  all_goals exact ⟨rfl, rfl, { hs with records := k' }⟩

theorem serve_agrees {c d e} {s : Box K St} (hc : okCfg c) (hd : okDesk d) (he : okEvent e) (hs : Wf s) :
    Agrees H.ans After (serve I H.ans c d e s) (Probe.serve H.shape c d e s.view) := by
  rcases e with v | j | ⟨j, r⟩ | a | ⟨pk, kref⟩
  · have : visitV (visitC v) = v := by
      cases v <;> simp only [visitV, visitC, bV_buf he.1]
      exacts [by rw [bV_buf he.2], by rw [bV_buf he.2], by rw [bV_buf he.2.1, bV_buf he.2.2]]
    exact run_agrees H hc hd hs (x := (porter.begin (flaky I) ledger shelf · · · · (visitC v)))
      (p := (Account.begin H.shape · v)) fun w v' z h l r hr => WP.spec_mono (AccountPlay.begin_spec H z h l r _ hr) fun ⟨_, _, _, _⟩ g =>
      ⟨this ▸ g.1, g.2.1, g.2.2 ▸ hr⟩
  · have ej : s.view.renewals[j]?.join = s.renewals[j]?.join.map renewalV := by
      simp only [Box.view, List.getElem?_map]; rcases s.renewals[j]? with _ | _ | _ <;> rfl
    simp only [serve, Probe.serve, ej]
    rcases g : s.renewals[j]?.join with _ | n
    · exact .pure ⟨rfl, rfl, hs⟩
    have := run_agrees H (s := { s with renewals := s.renewals.set j none }) hc hd
      { hs with renewals := fun i hi => hs.renewals i ((List.mem_or_eq_of_mem_set hi).resolve_right nofun) }
      (x := fun h w l r => do let (y, h, l) ← porter.renew (flaky I) ledger h w l n; .ok (y, h, l, r))
      (p := (Account.renew H.shape · (renewalV n))) fun w v z h l r hr => by
        obtain ⟨⟨_, _, _⟩, e, q⟩ := WP.spec_imp_exists (renew_spec H z h l r n
          (hs.renewals n (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))))
        simp only [e, bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨q.1, q.2, hr⟩
    simp only [Box.view, List.map_set, Option.map_none] at this
    exact this
  · have ej : s.view.jobs[j]?.join = s.jobs[j]?.join.map errandV := by
      simp only [Box.view, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
    have back : failV bV (answerC r) = r := by
      rcases r with e | b
      · exact congrArg Except.error (errV_errC fun s x => he.2 s (x ▸ rfl))
      · exact congrArg Except.ok (bV_buf (he.1 b rfl))
    simp only [serve, Probe.serve, ej]
    rcases g : s.jobs[j]?.join with _ | job
    · exact .pure ⟨rfl, rfl, hs⟩
    have := run_agrees H (s := { s with jobs := s.jobs.set j none }) hc hd
      { hs with jobs := fun i hi => hs.jobs i ((List.mem_or_eq_of_mem_set hi).resolve_right nofun) }
      (x := fun h _ l x => porter.resume (flaky I) ledger shelf h l x job (answerC r))
      (p := fun _ => Account.resume r (errandV job)) fun w v z h l x hr => by
        have := AccountPlay.resume_spec H h l x job (hs.jobs job (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))) (answerC r) hr
        rwa [back] at this
    simp only [Box.view, List.map_set, Option.map_none] at this
    exact this
  · refine .pure ⟨rfl, ?_, { hs with records := fun y x e => ?_ }⟩
    · simp only [Box.view, Probe.Box.mk.injEq, true_and, and_true]
      funext y; by_cases e : y = a <;> simp [e]
    · by_cases g : y = a
      · simp [g] at e
      · exact hs.records y x (by simpa [g] using e)
  · refine (Agrees.ask _).map ?_
    rintro k _ rfl
    refine ⟨rfl, rfl, { hs with keys := fun x hx => ?_ }⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hs.keys x hx
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact he

theorem game_follows (b j) : Follows H.ans (game I H.ans b j) (probing H.shape b j)
    fun s s' => s'.1 = s.1 ∧ s'.2 = s.2.view ∧ Wf s.2 where
  init h := by
    obtain ⟨⟨_, h'⟩, e, v, rfl, a, b⟩ := WP.spec_imp_exists (H.rand h 32#usize (by simp))
    refine ⟨({}, { decoy := bV v }), ({}, { decoy := bV v }), h', ?_, ?_, rfl, rfl,
      by simp [bV, bytesV] at a ⊢; omega, nofun, nofun, nofun, nofun⟩
    · show Option.bind (Run.call _ h) _ = _
      rw [Run.call, e]; rfl
    · exact (exec_map ..).trans (congrArg (Option.map _) (congrArg some b.symm))
  tick _ _ _ h := h
  judge _ _ _ h := congrArg _ h.1.symm
  step := by
    rintro (⟨c, d, e⟩ | ⟨c, a, x⟩) ⟨w, s⟩ ⟨_, _⟩ q ⟨e₁, e₂, p⟩ <;> dsimp only at e₁ e₂ p <;> subst e₁ e₂ <;>
      refine .det ?_ <;> simp only [probing, probe]
    · split_ifs
      · exact .pure ⟨rfl, rfl, rfl, p⟩
      · exact (serve_agrees H q.1 q.2.1 q.2.2 p).map fun _ _ z => ⟨z.1, by rw [z.1], z.2⟩
    · refine .pure ?_
      cases s.view.ref c.key with
      | none => exact ⟨trivial, rfl, rfl, p⟩
      | some k =>
      dsimp only
      cases e : Harden.Record.bytes _ with
      | error => exact ⟨trivial, rfl, rfl, p⟩
      | ok r =>
      have l : r.length < 2 ^ 20 := by
        unfold Harden.Record.bytes put8 at e
        split_ifs at e with g <;> cases e
        simp [Stretch.bytes, be32] at g ⊢; omega
      simp only [Except.toOption]
      split_ifs
      · exact ⟨trivial, rfl, rfl, p⟩
      · exact ⟨trivial, rfl, rfl, p⟩
      refine ⟨trivial, rfl, ?_, { p with records := fun y z e => ?_ }⟩
      · simp only [Box.view, Probe.Box.mk.injEq, true_and, and_true]
        funext y; by_cases e : y = a <;> simp [e, bV_buf (lt32 l)]
      · by_cases g : y = a
        · simp only [g, Function.update_self, Option.mem_def, Option.some.injEq] at e; exact e ▸ WebPlay.small_buf l
        · exact p.records y z (by simpa [g] using e)

open Final Final.Model Code ENNReal
variable (X : Setting) {M : Model Final.Bytes Pw.H} (N : M.Slices)

theorem probe_code (b j) : X.Same N (onProbe X b j) (probing X.shapes b j) :=
  X.same N (probing_linear _ b j) (fun O => ⟨_, @game_follows _ _ _ _ O (X.hs O) _ (X.spec O) b j⟩)
    fun _ _ => by constructor <;> simp only [onProbe, game]

theorem onCode {work δ} (c : Unsounded (M := M) X.shapes X.played work δ) : OnCode X N work δ := fun past A b O h s => by
  have e x j := ((probe_code X N x j _).1 O true).trans
    (congrArg (fun A => X.played (probing X.shapes x j) A true) (clip_small (onProbe X x j O) s))
  exact (gap_of (e false _) (e true _) rfl).trans_le ((c past A b h).trans_eq (congrArg (· + _) (e false _).symm))

end Sylvanite.Impl.Pw.ProbePlay
