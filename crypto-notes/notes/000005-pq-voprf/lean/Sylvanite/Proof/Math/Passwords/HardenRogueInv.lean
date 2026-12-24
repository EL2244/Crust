import Sylvanite.Proof.Math.Passwords.HardenRogueWp
/-! The invariant of the web server against a malicious service. -/
namespace Sylvanite.Pw.Harden
open Final Sylvanite.Comp Contract
variable {K St SK W : Type} (C : Contract K St W) (shape : Bytes → Option Shape)

namespace Contract
def inp (pw : Bytes) : Bytes := hashF C.f num(digestBytes) "input" [pw]
def In (w : W) (pw x : Bytes) : Prop := x = C.inp pw ∧ C.seen w (frame "input" [pw])
def Zero (w : W) : Prop := ∃ s, C.seen w s ∧ first num(digestBytes) (C.f s) = List.replicate num(digestBytes) 0
def opens (r : Record) (t a pw y : Bytes) : Except Err Bytes :=
  discloseF C.f (rwF C.f C.hard r.stretch r.kref t (C.inp pw) y) [str "harden", a] r.envelope

def JobOk (w : W) (j : Job St) : Prop :=
  C.In w j.pw j.p.x ∧ (∀ s ∈ j.p.states, C.st w s.1 j.p.record.kref j.p.tag j.p.x) ∧ j.p.record.handle.length = 32 ∧
    match j.kind with
    | .inl s => s.length = 32 ∧ j.p.record.stretch.ok
    | .inr (none, _) => j.p.record.envelope = List.replicate num(64 + digestBytes) 0
    | .inr (some b, _) => Record.read.all b = .ok j.p.record

def Good (w : W) (l : Entry) : Prop := ∃ r y, Record.read.all l.record = .ok r ∧ C.seen w (frame "input" [l.pw]) ∧
  C.out r.kref l.tag (C.inp l.pw) y ∧ C.seen w (C.rwS r.stretch r.kref l.tag (C.inp l.pw) y) ∧
  C.seen w (tagS (rwF C.f C.hard r.stretch r.kref l.tag (C.inp l.pw) y) r.envelope l.account) ∧
  C.opens r l.tag l.account l.pw y = .ok l.secret

structure Inv (s : Shop K St) (w : W) : Prop where
  keys : ∀ k ∈ s.keys, C.key w k.2 k.1
  jobs : ∀ j, some j ∈ s.jobs → C.JobOk w j
  opened : ∀ o ∈ s.opened, o.1.secret.length = 32 ∧ o.1.handle.length = 32 ∧ ∀ x ∈ o.1.stale, C.In w o.2 x
  log : ∀ l ∈ s.log, (l.record = [] ∧ C.Zero w) ∨ C.Good w l
  denied : ∀ d ∈ s.denied, ∀ b ∈ d.1, ∃ r y, Record.read.all b = .ok r ∧ C.out r.kref d.2.1 (C.inp d.2.2.2) y ∧
    C.opens r d.2.1 d.2.2.1 d.2.2.2 y = .error .denied

variable {C} {w w' : W}
theorem In.le {pw x} (h : C.In w pw x) (l : C.Le w w') : C.In w' pw x := ⟨h.1, l.seen _ h.2⟩
theorem JobOk.le {j} (h : C.JobOk w j) (l : C.Le w w') : C.JobOk w' j :=
  ⟨h.1.le l, fun s m => l.st _ _ _ _ (h.2.1 s m), h.2.2⟩
theorem Inv.le {s} (h : C.Inv s w) (l : C.Le w w') : C.Inv s w' :=
  ⟨fun k m => l.key _ _ (h.keys k m), fun j m => (h.jobs j m).le l,
    fun o m => ⟨(h.opened o m).1, (h.opened o m).2.1, fun x e => ((h.opened o m).2.2 x e).le l⟩,
    fun e m => (h.log e m).imp (fun ⟨a, s, b, c⟩ => ⟨a, s, l.seen _ b, c⟩)
      fun ⟨r, y, a, b, c, d, e, g⟩ => ⟨r, y, a, l.seen _ b, c, l.seen _ d, l.seen _ e, g⟩, h.denied⟩

def WebOk (C : Contract K St W) (w : W) (v : Web K) : Prop :=
  v.stretch.ok ∧ ∀ k ∈ v.key :: v.older, C.key w k.2 k.1

theorem web_we (c : Cfg) {keys : List (Key K)} (h : ∀ k ∈ keys, C.key w k.2 k.1) :
    C.WE (c.web keys : Party K St SK _) w (fun v w' => C.WebOk w' v) fun _ => True :=
  (WE.check _ (by simp)).bind fun _ _ l e => (WE.need _ trivial).bind fun k _ l' e' => .pure'
    ⟨by simp_all, fun x m => l'.key _ _ (l.key _ _ (h x (by
      rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_of_getElem? e'
      · obtain ⟨_, -, m⟩ := List.mem_filterMap.1 m; exact List.mem_of_getElem? m)))⟩

theorem start_we {v : Web K} (h : C.WebOk w v) (a x r n) :
    C.WE (start shape v a x r n : Party K St SK _) w (fun o w' => o.2.account = a ∧ o.2.x = x ∧ o.2.record = r ∧
      ∀ s ∈ o.2.states, C.st w' s.1 r.kref o.2.tag x) fun _ => True := by
  refine (WE.need _ trivial).bind fun k w₁ l₁ e => (WE.lift _).bind fun t w₂ l₂ _ => (WE.lift _).bind fun _ w₃ l₃ _ => ?_
  have hk : C.key w₃ k r.kref := l₃.key _ _ (l₂.key _ _ (l₁.key _ _ (h.2 (r.kref, k) (by
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; rw [e]; simp))))
  refine (WE.mapM (I := fun w => C.key w k r.kref) (P := fun _ o w => C.st w o.2.1 r.kref t x)
    (fun _ _ l => l.key _ _) (fun _ _ _ _ l => l.st _ _ _ _) (fun _ w hw => ?_) _ hk).bind fun o _ _ e => .pure' ⟨rfl, rfl, rfl, ?_⟩
  · exact (WE.need _ trivial).bind fun _ _ l _ => (WE.call _).bind fun _ _ _ g => (WE.need _ trivial).bind
      fun o _ l' e => (WE.check _ (by simp)).bind fun _ _ l₂ _ =>
        .pure' (l₂.st _ _ _ _ (l'.st _ _ _ _ (g o e _ (l.key _ _ hw))))
  · intro s m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    exact @And.right _ _ (List.forall₂_iff_zip.1 e) () _ (by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mp
      have := e.length_eq
      exact List.mem_iff_getElem.2 ⟨i, by simp_all, by simp⟩)

theorem input_we (pw) {Ψ} : C.WE (input pw : Party K St SK _) w (fun x w' => C.In w' pw x) Ψ := WE.hash _ _ _
theorem enrolment_we (k) : C.WE (enrolment shape k : Party K St SK _) w (fun _ _ => True) fun _ => True :=
  (WE.need _ trivial).bind fun _ _ _ _ => .pure' trivial

theorem begin_wp {s : Shop K St} (h : C.Inv s w) (c : Cfg) {first : Web K → Party K St SK (Bytes × Job St)}
    (hf : ∀ v w', C.Le w w' → C.WebOk w' v → C.WE (first v) w' (fun o w'' => C.JobOk w'' o.2) fun _ => True) :
    C.WP (s.begin c first) (fun o w' => C.Inv o.2 w') w := by
  rw [Shop.begin, wp_map]
  refine WP.mono ((web_we c h.keys).bind fun v w' l e => hf v w' l e) fun r w' e => ?_
  refine { h.le e.1 with jobs := fun j m => ?_ }
  rcases List.mem_append.1 m with m | m
  · exact (h.jobs j m).le e.1
  · rcases r with _ | r <;> simp [Except.toOption] at m
    exact m ▸ e.2

theorem rw_we {j : Job St} (h : C.JobOk w j) (resp) : C.WE (j.p.rw resp : Party K St SK _) w
    (fun k w' => ∃ y, C.out j.p.record.kref j.p.tag (C.inp j.pw) y ∧
      k = rwF C.f C.hard j.p.record.stretch j.p.record.kref j.p.tag (C.inp j.pw) y ∧
      C.seen w' (C.rwS j.p.record.stretch j.p.record.kref j.p.tag (C.inp j.pw) y)) (· ≠ .denied) :=
  (WE.agree _ _ h.2.1).bind fun y _ _ o => (WE.rw _ _ _ _ _).mono fun _ _ _ e => ⟨y, h.1.1 ▸ o, h.1.1 ▸ e⟩

theorem step_wp (q : Rogue) {s : Shop K St} (h : C.Inv s w) :
    C.WP (Shop.step shape q s : Hon K St SK _) (fun o w' => C.Inv o.2 w') w := by
  cases q with
  | load pk kref =>
    refine ⟨trivial, fun r w' l g => { h.le l with keys := fun k m => ?_ }⟩
    rcases List.mem_append.1 m with m | m
    · exact l.key _ _ (h.keys k m)
    · obtain ⟨x, m, rfl⟩ := List.mem_map.1 m
      exact g x (by simpa using m)
  | enrol c a pw s =>
    refine begin_wp h c fun v w' _ hv => (WE.check _ (by simp)).bind fun _ _ l₁ e => WE.bind (T := fun o w => C.JobOk w
      ⟨o.2.1, pw, .inl o.2.2⟩) ?_ fun _ _ _ e => .pure' e
    refine (WE.pure' (Φ := fun a _ => a = s) rfl).bind fun _ _ l₂ e₀ => (WE.rand _).bind fun hd _ l₃ lh =>
      (enrolment_we shape _).bind fun _ _ l₄ _ => (input_we _).bind fun x _ l₅ hx =>
        (start_we shape ⟨hv.1, fun k m => l₅.key _ _ (l₄.key _ _ (l₃.key _ _ (l₂.key _ _ (l₁.key _ _ (hv.2 k m)))))⟩
          _ _ _ _).bind fun o _ l₆ ⟨_, b, c, d⟩ => .pure' ?_
    exact ⟨b ▸ hx.le l₆, by simpa only [b, c] using d, c ▸ lh, by simpa [e₀] using e, c ▸ hv.1⟩
  | verify c a pw rec =>
    refine begin_wp h c fun v w' _ hv => WE.bind (T := fun o w => C.JobOk w ⟨o.2.1, pw, .inr (rec, o.2.2)⟩) ?_
      fun _ _ _ e => .pure' e
    refine (WE.hash _ _ _).bind fun hd _ l₁ lh => WE.bind (T := fun r _ => r.handle.length = 32 ∧
      match rec with | none => r.envelope = List.replicate num(64 + digestBytes) 0 | some b => Record.read.all b = .ok r) ?_
      fun r _ l₂ hr => (input_we _).bind fun x _ l₃ hx =>
        (start_we shape ⟨hv.1, fun k m => l₃.key _ _ (l₂.key _ _ (l₁.key _ _ (hv.2 k m)))⟩ _ _ _ _).bind
          fun o _ l₄ ⟨_, b, c, d⟩ => .pure' ?_
    · cases rec
      · exact .pure' ⟨lh.1 ▸ length_hashF _ (by decide) .., rfl⟩
      · exact (WE.lift _).mono fun _ _ _ e => ⟨(Record.read_eq_ok.1 e).1, e⟩
    · exact ⟨b ▸ hx.le l₄, by simpa only [b, c] using d, c ▸ hr.1, by cases rec <;> exact c ▸ hr.2⟩
  | rekey c i =>
    refine begin_wp h c fun v w' l₀ hv => (WE.need _ trivial).bind fun ⟨o, pw⟩ _ l₁ e => WE.bind
      (T := fun o w => C.JobOk w ⟨o.2.1, pw, .inl o.2.2⟩) ?_ fun _ _ _ e => .pure' e
    obtain ⟨a₁, a₂, a₃⟩ := h.opened _ (List.mem_of_getElem? e)
    refine (enrolment_we shape _).bind fun _ _ l₂ _ => (WE.need _ trivial).bind fun x _ l₃ hx =>
      (start_we shape ⟨hv.1, fun k m => l₃.key _ _ (l₂.key _ _ (l₁.key _ _ (hv.2 k m)))⟩ _ _ _ _).bind
        fun o _ l₄ ⟨_, b, c, d⟩ => .pure' ?_
    exact ⟨b ▸ (a₃ x hx).le (l₀.trans (l₁.trans (l₂.trans (l₃.trans l₄)))), by simpa only [b, c] using d, c ▸ a₂,
      a₁, c ▸ hv.1⟩
  | finish j resp =>
    have k : ∀ w', C.Le w w' → ∀ x, some x ∈ s.jobs.set j none → C.JobOk w' x := fun _ l x m =>
      (h.jobs x ((List.mem_or_eq_of_mem_set m).resolve_right (by simp))).le l
    simp only [Shop.step]
    split
    · exact h
    · rename_i p pw sec e
      have hj := h.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      rw [wp_map]
      refine WP.mono (WE.bind (Φ := fun b w' => C.Good w' ⟨b, p.tag, p.account, pw, sec⟩) (Ψ := fun _ => True) ((rw_we hj resp).mono
          (fun _ _ _ => id) fun _ _ => trivial) fun key _ l₁ ⟨y, o, ek, sr⟩ => (WE.enclose _ _ hj.2.2.2.1).bind
          fun e _ l₂ ⟨le, d, st⟩ => (WE.lift _).mono fun b _ l₃ hb => ?_) fun r w' e => ?_
      · subst ek
        exact ⟨{ p.record with envelope := e }, y, Record.read_eq_ok.2 ⟨hj.2.2.1, hj.2.2.2.2, le, hb⟩,
          l₃.seen _ (l₂.seen _ (l₁.seen _ hj.1.2)), o, l₃.seen _ (l₂.seen _ sr), l₃.seen _ st, d⟩
      · refine { h.le e.1 with jobs := k _ e.1, log := fun l m => ?_ }
        rcases List.mem_append.1 m with m | m
        · rcases r with _ | r <;> simp [Except.toOption] at m
          exact .inr (m ▸ e.2)
        · exact (h.le e.1).log l m
    · rename_i p pw rec stale e
      have hj := h.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      rw [wp_map]
      refine WP.mono (WE.bind (Φ := fun (o : Opened) w' => o.handle = p.record.handle ∧ (∀ x ∈ o.stale, x = p.x) ∧
          ∃ y, C.out p.record.kref p.tag (C.inp pw) y ∧ C.seen w' (C.rwS p.record.stretch p.record.kref p.tag (C.inp pw) y) ∧
            C.seen w' (tagS (rwF C.f C.hard p.record.stretch p.record.kref p.tag (C.inp pw) y) p.record.envelope p.account) ∧
            C.opens p.record p.tag p.account pw y = .ok o.secret)
        (Ψ := fun e => e = .denied → ∃ y, C.out p.record.kref p.tag (C.inp pw) y ∧
          C.opens p.record p.tag p.account pw y = .error .denied) ((rw_we hj resp).mono
          (fun _ _ _ => id) fun _ a b => absurd b a) fun key _ l₁ ⟨y, o, ek, sr⟩ =>
          ((WE.disclose _ _ _).mono (fun _ _ _ => id) fun _ d _ => ⟨y, o, by subst ek; exact d⟩).bind
          fun sec _ l₂ ⟨d, st⟩ => .pure' ?_) fun r w' e => ?_
      · subst ek
        exact ⟨rfl, by cases stale <;> simp, y, o, l₂.seen _ sr, st, d⟩
      rcases r with err | o
      · have e2 := e.2
        refine { h.le e.1 with jobs := k _ e.1, denied := fun d m b hb => ?_ }
        dsimp only at m
        split_ifs at m with c
        · rcases List.mem_cons.1 m with rfl | m
          · obtain ⟨y, a⟩ := e2 c
            obtain rfl : rec = some b := hb
            exact ⟨_, y, hj.2.2.2, a⟩
          · exact h.denied d m b hb
        · exact h.denied d m b hb
      obtain ⟨l, e₁, e₂, y, o₁, o₂, o₃, o₄⟩ := e
      refine { h.le l with jobs := k _ l, opened := fun x m => ?_, log := fun x m => ?_ }
      · rcases List.mem_append.1 m with m | m
        · exact (h.le l).opened x m
        · obtain rfl := List.mem_singleton.1 m
          exact ⟨length_discloseF _ o₄, e₁ ▸ hj.2.2.1, fun x m => e₂ x m ▸ hj.1.le l⟩
      · rcases List.mem_cons.1 m with rfl | m
        · cases rec
          · refine .inl ⟨rfl, _, o₃, ?_⟩
            have z : p.record.envelope = _ := hj.2.2.2
            unfold opens discloseF at o₄
            split_ifs at o₄ with c
            exact c.2.trans (by rw [z]; simp)
          · exact .inr ⟨_, y, hj.2.2.2, l.seen _ hj.1.2, o₁, o₂, o₃, o₄⟩
        · exact (h.le l).log x m

theorem inv_init : C.Inv {} w := ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- Two distinct hashed strings whose hashes have the same first `digestBytes` bytes. -/
def Clashes (C : Contract K St W) (w : W) : Prop :=
  ∃ a b, C.seen w a ∧ C.seen w b ∧ a ≠ b ∧ first num(digestBytes) (C.f a) = first num(digestBytes) (C.f b)

theorem Good.unique {l l' : Entry} (h : C.Good w l) (h' : C.Good w l') (e : l.record = l'.record)
    (n : ¬ C.Clashes w) : l = l' := by
  have nc : ∀ {a b}, C.seen w a → C.seen w b → first num(digestBytes) (C.f a) = first num(digestBytes) (C.f b) → a = b :=
    fun p q r => by_contra fun d => n ⟨_, _, p, q, d, r⟩
  obtain ⟨r, y, a₁, a₂, -, a₃, a₄, a₅⟩ := h
  obtain ⟨r', y', b₁, b₂, -, b₃, b₄, b₅⟩ := h'
  obtain rfl : r = r' := by simpa [← e, a₁] using b₁
  have t : ∀ {t a pw y s}, C.opens r t a pw y = .ok s → first num(digestBytes) (C.f (tagS
      (rwF C.f C.hard r.stretch r.kref t (C.inp pw) y) r.envelope a)) = r.envelope.drop 64 := fun o => by
    unfold opens discloseF at o
    split_ifs at o with c
    exact c.2
  have e₁ := (frame_inj (nc a₄ b₄ ((t a₅).trans (t b₅).symm))).2
  simp only [List.cons.injEq, true_and, and_true] at e₁
  have e₂ := (frame_inj (nc a₃ b₃ e₁.1)).2
  simp only [List.cons.injEq, true_and, and_true] at e₂
  have e₃ := (frame_inj (nc a₂ b₂ e₂.2.2.1)).2
  simp only [List.cons.injEq, and_true] at e₃
  obtain ⟨_, _, _, _, _⟩ := l
  obtain ⟨_, _, _, _, _⟩ := l'
  dsimp only at *
  obtain ⟨rfl, -, -, rfl, -⟩ := e₂
  obtain ⟨-, rfl⟩ := e₁
  subst e e₃
  obtain rfl := Except.ok.inj (a₅.symm.trans b₅)
  rfl

theorem read_nil {r} : Record.read.all [] ≠ .ok r := nofun

theorem Inv.binding {s} (h : C.Inv s w) {sh} (b : (binding sh).judge (SK := SK) () s = true) : C.Clashes w ∨ C.Zero w := by
  by_contra n
  rw [not_or] at n
  have g : ∀ l ∈ s.log, C.Good w l := fun l m => (h.log l m).resolve_left fun z => n.2 z.2
  obtain ⟨l, m, c⟩ := List.any_eq_true.1 b
  rcases of_decide_eq_true c with c | ⟨l', m', e, d⟩
  · obtain ⟨r, _, a, -⟩ := g l m
    exact read_nil (c ▸ a)
  · exact d ((g l m).unique (g l' m') e n.1)

theorem Inv.denying {s} (h : C.Inv s w) (u : ∀ r t x y y', C.out r t x y → C.out r t x y' → y = y') {sh} :
    (denying sh).judge (SK := SK) () s = false := by
  refine List.any_eq_false.2 fun l m c => ?_
  obtain ⟨r, y, a, o, d⟩ := h.denied _ (of_decide_eq_true c) _ rfl
  rcases h.log l m with z | ⟨r', y', a', -, o', -, -, d'⟩
  · exact read_nil (z.1 ▸ a)
  · obtain rfl : r = r' := by simpa [a] using a'
    obtain rfl := u _ _ _ _ _ o o'
    cases d.symm.trans d'
end Contract
end Sylvanite.Pw.Harden
