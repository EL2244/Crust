import Refine.NunatakCores.Statement.Runs
import Refine.NunatakCores.Proof.Party.Once
/-! # Runs of a holder -/
noncomputable section
namespace Refine.NunatakCores.Proof.Runs
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Common (Bytes)

variable {p : Profile} {log new : List Event} {m m' : Memory Flying}
def Made (log : List Event) (g : Bytes) : Prop := ∃ S R, .made g S R ∈ log
def Allowed (p : Profile) (log : List Event) (g h : Bytes) : Prop := ∃ S R, .made g S R ∈ log ∧ Approve p S R ∧ (R ≠ 0 → .approved g R h ∈ log)
theorem Made.grow {g} (h : Made log g) : Made (new ++ log) g := let ⟨S, R, x⟩ := h; ⟨S, R, List.mem_append_right _ x⟩
theorem Allowed.grow {g x} (h : Allowed p log g x) : Allowed p (new ++ log) g x :=
  let ⟨S, R, a, b, c⟩ := h; ⟨S, R, List.mem_append_right _ a, b, fun z => List.mem_append_right _ (c z)⟩

/-- The log holds the steps of an attempt in flight. -/
structure Flown (p : Profile) (log : List Event) (key : Ident) (f : Flying) : Prop where
  last : f.sent ≤ p.stages.val + 1
  allowed : Allowed p log key.1 f.message
  alone : ∀ n h x, .sent key n h x ∈ log → n ≤ f.sent ∧ h = f.message
  sent : ∃ x, .sent key f.sent f.message x ∈ log
  passed : ∀ j < f.sent, .passed key j f.message ∈ log
  taken : f.waits = false → .passed key f.sent f.message ∈ log
structure Good (p : Profile) (log : List Event) (a : Opened Flying) : Prop where
  made : .made a.key.1 a.signers a.approvers ∈ log ∧ Approve p a.signers a.approvers
  approved : ∀ h ∈ a.approved, Allowed p log a.key.1 h
  ready : a.flight = none → ∀ n h x, .sent a.key n h x ∉ log
  flown : ∀ f ∈ a.flight, Flown p log a.key f
def Sorted (p : Profile) (log : List Event) : Prop := ∀ later e earlier, log = later ++ e :: earlier → e.After p earlier
structure Inv (p : Profile) (m : Memory Flying) (log : List Event) : Prop where
  apart : m.Apart
  names : ∀ x ∈ m.names, Made log x.1
  attempts : ∀ a ∈ m.attempts, Good p log a
  sent : ∀ key n h x, .sent key n h x ∈ log → Made log key.1
  opened : ∀ x, .opened x ∈ log → x ∉ m.names ∧ Made log x.1
  sorted : Sorted p log

theorem Flown.grow {key f} (h : Flown p log key f) (hn : ∀ n h x, .sent key n h x ∉ new) : Flown p (new ++ log) key f :=
  ⟨h.last, h.allowed.grow, fun n y x c => h.alone n y x ((List.mem_append.1 c).resolve_left (hn n y x)),
    h.sent.imp fun _ => List.mem_append_right _, fun j c => List.mem_append_right _ (h.passed j c), fun c => List.mem_append_right _ (h.taken c)⟩
theorem Good.grow {a} (h : Good p log a) (hn : ∀ n h x, .sent a.key n h x ∉ new) : Good p (new ++ log) a :=
  ⟨⟨List.mem_append_right _ h.made.1, h.made.2⟩, fun y c => (h.approved y c).grow,
    fun c n y x d => h.ready c n y x ((List.mem_append.1 d).resolve_left (hn n y x)), fun f c => (h.flown f c).grow hn⟩
theorem Sorted.cons {e} (h : Sorted p log) (he : e.After p log) : Sorted p (e :: log) := by
  rintro (_ | ⟨x, later⟩) e' earlier c
  · cases c; exact he
  · exact h later e' earlier (List.cons.inj c).2
theorem names_sub (k : ∀ x' ∈ m'.items, ∃ x ∈ m.items, x'.id = x.id ∧ x'.item = x.item) : ∀ x ∈ m'.names, x ∈ m.names := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, e, -⟩ := k y hy
  exact e ▸ List.mem_map_of_mem hz
theorem target_mem {b a} (h : a ∈ Signer.target m b) : a ∈ m.attempts := by
  obtain ⟨i, -, c⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_of_getElem? c

/-- Events that are no step and open no item. -/
theorem Inv.quiet (I : Inv p m log) (ha : m'.Apart) (hn : ∀ x ∈ m'.names, x ∈ m.names ∨ Made (new ++ log) x.1 ∧ .opened x ∉ log)
    (q1 : ∀ key n h x, .sent key n h x ∉ new) (q2 : ∀ x, .opened x ∉ new) (so : Sorted p (new ++ log))
    (hg : ∀ a ∈ m'.attempts, a ∈ m.attempts ∨ Good p (new ++ log) a) : Inv p m' (new ++ log) := by
  refine ⟨ha, fun x hx => (hn x hx).elim (fun c => (I.names x c).grow) (·.1), fun a c => (hg a c).elim (fun d => (I.attempts a d).grow (q1 _)) id,
    fun key n h x c => (I.sent key n h x ((List.mem_append.1 c).resolve_left (q1 key n h x))).grow, fun x c => ?_, so⟩
  have c := (List.mem_append.1 c).resolve_left (q2 x)
  exact ⟨fun d => (hn x d).elim (I.opened x c).1 fun e => e.2 c, (I.opened x c).2.grow⟩

theorem Inv.sends (I : Inv p m log) {P A b more a o} (hp : P.share.group.profile = p) (ta : a ∈ Signer.target m b)
    (kind : (b.getD 0 0).val = 0 ∨ (b.getD 0 0).val = 2) (ha : m'.Apart) (hn : ∀ x ∈ m'.names, x ∈ m.names)
    (adv : Signer.Advances P A m m' a more o)
    (rest : ∀ a' ∈ m'.attempts, if a'.key = a.key then o.isSome ∧ a' = { a with flight := o } else a' ∈ m.attempts) :
    Inv p m' (events P A m b more ++ log) := by
  have g := I.attempts a (target_mem ta)
  subst hp
  generalize hh : bytes A.message.val = h
  -- The step n, the item that it opens, and what the log holds before it.
  obtain ⟨n, ops, ev, o1, o2, aft, fl⟩ : ∃ n ops, events P A m b more = .sent a.key n h more :: ops ∧
      (∀ e ∈ ops, ∃ x ∈ m.names, e = .opened x ∧ x ∉ m'.names) ∧ ops.length ≤ 1 ∧ (Event.sent a.key n h more).After P.share.group.profile log ∧
      ∀ f ∈ o, f.sent = n ∧ f.message = h ∧ f.waits = true ∧ n ≤ P.share.group.profile.stages.val + 1 := by
    unfold Signer.Advances at adv
    rw [events, show Signer.target m b = some a from ta]
    simp only [Option.elim_some, if_pos kind, hh] at adv ⊢
    rcases ef : a.flight with _ | f <;> rw [ef] at adv <;> dsimp only at adv
    · refine ⟨0, [], by simp, by simp, by simp, ⟨by omega, fun n' h' x c => (g.ready ef _ _ _ c).elim, by simp, ?_⟩, ?_⟩
      · by_cases z : a.approvers = 0
        · exact ⟨_, _, g.made.1, g.made.2, fun c => (c z).elim⟩
        · exact g.approved h (adv.1 z)
      · rw [adv.2.2]; rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl, by omega⟩
    · have F := g.flown f ef
      obtain ⟨e1, e2, adv⟩ := adv
      have last := F.last
      have aft : (Event.sent a.key (f.sent + 1) h more).After P.share.group.profile log :=
        ⟨by omega, fun n' h' x c => ⟨Nat.lt_succ_of_le (F.alone _ _ _ c).1, (F.alone _ _ _ c).2.trans e1⟩, fun j c => e1 ▸
          (Nat.lt_succ_iff_lt_or_eq.1 c).elim (F.passed j) fun d => d ▸ F.taken e2, e1 ▸ F.allowed⟩
      split at adv
      · rename_i z
        exact ⟨f.sent + 1, [], by simp [z], by simp, by simp, aft, by simp [adv.2]⟩
      · rename_i z
        obtain ⟨x, x1, x2, -, x4, adv⟩ := adv
        refine ⟨f.sent + 1, [.opened x.id], by simp [show ¬ f.sent = P.share.group.profile.stages.val + 1 by omega, x2],
          fun e c => ⟨x.id, List.mem_map_of_mem x1, List.mem_singleton.1 c, x4⟩, by simp, aft, ?_⟩
        split at adv
        · rw [adv.2]; rintro _ ⟨⟩; exact ⟨rfl, e1, rfl, by omega⟩
        · obtain ⟨own, -, adv⟩ := adv
          rw [adv]; rintro _ ⟨⟩; exact ⟨rfl, e1, rfl, by omega⟩
  have q : ∀ key n h x, .sent key n h x ∉ ops := fun key n h x c => by obtain ⟨y, -, e, -⟩ := o1 _ c; cases e
  have mem : ∀ {key n' h' x}, .sent key n' h' x ∈ events P A m b more ++ log → key = a.key ∧ n' = n ∧ h' = h ∨ .sent key n' h' x ∈ log := fun c => by
    rw [ev, List.cons_append, List.mem_cons, List.mem_append] at c
    rcases c with c | c | c
    · cases c; exact .inl ⟨rfl, rfl, rfl⟩
    exacts [(q _ _ _ _ c).elim, .inr c]
  have al : Allowed P.share.group.profile log a.key.1 h := aft.2.2.2
  refine ⟨ha, fun x c => (I.names x (hn x c)).grow, fun a' c => ?_, fun key n' h' x c => ?_, fun x c => ?_, ?_⟩
  · have r := rest a' c
    split at r
    · obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 r.1
      obtain ⟨f1, f2, f3, f4⟩ := fl f rfl
      rw [r.2]
      refine ⟨⟨List.mem_append_right _ g.made.1, g.made.2⟩, fun y c => (g.approved y c).grow, fun c => (by cases c), ?_⟩
      rintro _ ⟨⟩
      refine ⟨f1 ▸ f4, f2 ▸ al.grow, fun n' h' x c => ?_, ⟨more, by rw [ev, f1, f2]; exact List.mem_cons_self⟩,
        fun j c => List.mem_append_right _ (f2 ▸ aft.2.2.1 j (f1 ▸ c)), fun c => (by rw [f3] at c; cases c)⟩
      rw [f1, f2]
      exact (mem c).elim (fun d => ⟨d.2.1.le, d.2.2⟩) fun d => ⟨(aft.2.1 _ _ _ d).1.le, (aft.2.1 _ _ _ d).2⟩
    · rename_i ne
      refine (I.attempts a' r).grow fun n' h' x c => ?_
      rw [ev, List.mem_cons] at c
      exact c.elim (fun d => ne (Event.sent.inj d).1) (q _ _ _ _)
  · exact (mem c).elim (fun d => d.1 ▸ Made.grow ⟨_, _, g.made.1⟩) fun d => (I.sent _ _ _ _ d).grow
  · rw [ev, List.cons_append, List.mem_cons, List.mem_append] at c
    rcases c with c | c | c
    · cases c
    · obtain ⟨y, y1, e, y2⟩ := o1 _ c
      cases e
      exact ⟨y2, (I.names _ y1).grow⟩
    · exact ⟨fun d => (I.opened x c).1 (hn x d), (I.opened x c).2.grow⟩
  · rw [ev, List.cons_append]
    refine Sorted.cons ?_ ⟨aft.1, fun n' h' x c => aft.2.1 n' h' x ((List.mem_append.1 c).resolve_left (q _ _ _ _)),
      fun j c => List.mem_append_right _ (aft.2.2.1 j c), al.grow⟩
    rcases ops with _ | ⟨e, _ | _⟩
    · exact I.sorted
    · obtain ⟨y, y1, rfl, -⟩ := o1 e List.mem_cons_self
      exact I.sorted.cons fun c => (I.opened y c).1 y1
    · simp at o2

theorem Inv.entry (I : Inv p m log) {P A b len more} (hp : P.share.group.profile = p)
    (e : Signer.entry P A m b = some (.ok (len, more), m')) : Inv p m' (events P A m b more ++ log) := by
  obtain ⟨ha, k, o⟩ := (once_holds P A m b m' I.apart).2 len more e
  have hn := names_sub k
  split at o
  · obtain ⟨a, ta, o, adv, rest⟩ := o
    exact I.sends hp ta ‹_› ha hn adv rest
  rename_i kind
  obtain ⟨-, rest⟩ := o
  rcases ta : Signer.target m b with _ | a
  · rw [events, ta]
    refine I.quiet (new := []) ha (fun x c => .inl (hn x c)) (by simp) (by simp) I.sorted fun a' c => (rest a' c).imp_right ?_
    rintro ⟨a, c, -⟩; rw [ta] at c; cases c
  have g := I.attempts a (target_mem ta)
  rw [events, ta]
  simp only [Option.elim_some, if_neg kind]
  split
  · rename_i c1
    obtain ⟨k1, f, hf, f', e1, -⟩ := c1
    have F := g.flown f hf
    have n : a.flight.elim 0 (·.sent + 1) - 1 = f.sent := by rw [Option.mem_def.1 hf]; rfl
    rw [n]
    refine I.quiet ha (fun x c => .inl (hn x c)) (by simp) (by simp) (I.sorted.cons (e1 ▸ F.sent)) fun a' c => (rest a' c).imp_right ?_
    rintro ⟨a₀, c₀, ⟨-, f₀, hf₀, f₁, -, -, ⟨s, -, rfl, -⟩, rfl⟩ | ⟨k4, -⟩⟩
    swap
    · omega
    rw [ta] at c₀; cases c₀
    cases (Option.mem_def.1 hf).symm.trans hf₀
    have G := g.grow (new := [.passed a.key f.sent (bytes A.message.val)]) (by simp)
    have F' := G.flown f hf
    refine ⟨G.made, G.approved, fun c => (by cases c), ?_⟩
    rintro _ ⟨⟩
    exact ⟨F'.last, F'.allowed, F'.alone, F'.sent, F'.passed, fun _ => e1 ▸ List.mem_cons_self⟩
  rename_i c1
  split
  · rename_i c2
    refine I.quiet ha (fun x c => .inl (hn x c)) (by simp) (by simp) (I.sorted.cons trivial) fun a' c => (rest a' c).imp_right ?_
    rintro ⟨a₀, c₀, ⟨k1, -⟩ | ⟨-, -, y, hy, e1, e2, rfl⟩⟩
    · omega
    rw [ta] at c₀; cases c₀
    have G := (I.attempts y hy).grow (new := [.approved a.key.1 a.approvers (bytes A.message.val)]) (by simp)
    refine ⟨G.made, ?_, G.ready, G.flown⟩
    rintro _ ⟨⟩
    exact ⟨_, _, List.mem_cons_of_mem _ (e1 ▸ g.made.1), g.made.2, fun _ => e1 ▸ List.mem_cons_self⟩
  · rename_i c2
    refine I.quiet (new := []) ha (fun x c => .inl (hn x c)) (by simp) (by simp) I.sorted fun a' c => (rest a' c).imp_right ?_
    rintro ⟨a₀, c, ⟨k1, f, hf, f', e1, -, t, -⟩ | ⟨k4, mc, -⟩⟩ <;> rw [ta] at c <;> cases c
    exacts [(c1 ⟨k1, f, hf, f', e1, t⟩).elim, (c2 ⟨k4, mc⟩).elim]

theorem inv (r : Run p m log) : Inv p m log := by
  induction r with
  | new => exact ⟨by simp [Memory.Apart, Memory.names, Memory.keys], by simp [Memory.names], by simp, by simp, by simp,
      fun l e x c => by simp at c⟩
  | entry P A b len more m' _ hp e I => exact I.entry hp e
  | shrink m' _ s I => exact I.quiet (new := []) s.1 (fun x c => .inl (names_sub s.2.1 x c)) (by simp) (by simp) I.sorted fun a c => .inl (s.2.2 c)
  | @withdraw m log _ I =>
    refine I.quiet (new := []) ?_ (fun x c => .inl c) (by simp) (by simp) I.sorted fun a c => .inr ?_
    · have : m.withdrawn.keys = m.keys := by simp [Memory.keys, Memory.withdrawn, Function.comp_def]
      unfold Memory.Apart; rw [this]; exact I.apart
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 c
      have g := I.attempts y hy
      exact ⟨g.made, fun _ c => (by cases c), g.ready, g.flown⟩
  | @pass m log o made _ ho nd fresh I =>
    have new : ∀ g, Made log g → g ≠ bytes made.digest.val := fun g ⟨S, R, c⟩ e => fresh S R (e ▸ c)
    refine I.quiet (new := [_]) (Memory.pass_apart I.apart o made (fun x c => new _ ?_) nd) (fun x c => ?_) (by simp) (by simp)
      (I.sorted.cons trivial) fun a c => (m.pass_attempts o made a c).imp_right ?_
    · rcases List.mem_append.1 c with c | c
      · exact I.names x c
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c
        exact ⟨_, _, (I.attempts a ha).made.1⟩
    · exact (((spentOnce_holds _ m I.apart).2.2.2.2.2.2 o made).1 x c).imp_right fun e =>
        ⟨⟨_, _, by rw [e]; exact List.mem_cons_self⟩, fun d => new _ (I.opened x d).2 e⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨⟨List.mem_cons_self, ho.approvers⟩, fun _ c => (by cases c), fun _ n h y c => ?_, fun _ c => (by cases c)⟩
      exact new _ (I.sent _ _ _ _ (by simpa using c)) rfl

theorem inOrder_holds : InOrder := fun _ _ _ r => (inv r).sorted

theorem events_bytes {P A b len more} (h : m.Apart) (e : Signer.entry P A m b = some (.ok (len, more), m')) :
    (events P A m b more).reverse.flatMap Event.bytes = more := by
  obtain ⟨-, -, o⟩ := (once_holds P A m b m' h).2 len more e
  unfold events
  split at o
  · obtain ⟨a, ta, -⟩ := o
    rw [show Signer.target m b = some a from ta]
    rename_i kind
    simp only [Option.elim_some, if_pos kind]
    generalize a.flight.elim 0 (·.sent + 1) = n
    by_cases c : n = 0 ∨ n = P.share.group.profile.stages.val + 2
    · simp [if_pos c, Event.bytes]
    · simp [if_neg c, Event.bytes]
  · rw [o.1]
    rcases Signer.target m b with _ | a
    · rfl
    simp only [Option.elim_some, if_neg ‹_›]
    repeat' split
    all_goals simp [Event.bytes]

theorem closes (r : Run p m log) : Run p m.closeFlights log := r.shrink _ (spentOnce_holds _ m (inv r).apart).2.2.2.1
theorem entries_run {P : Party} {A} (n : ℕ) : ∀ {m log b sent x m'}, Run P.share.group.profile m log → Signer.entries P A n m b sent = some (x, m') →
    Run P.share.group.profile m' (logOf P A n m b ++ log) ∧ ∀ out, x = .ok out → out = sent ++ (logOf P A n m b).reverse.flatMap Event.bytes := by
  induction n with
  | zero =>
    intro m log b sent x m' r e
    rcases b with _ | ⟨y, b⟩ <;> cases e
    · exact ⟨r, fun out c => by cases c; simp [logOf]⟩
    · exact ⟨closes r, fun out c => by cases c⟩
  | succ n ih =>
    intro m log b sent x m' r e
    rcases b with _ | ⟨y, b⟩
    · cases e; exact ⟨r, fun out c => by cases c; simp [logOf]⟩
    rw [Signer.entries] at e
    swap
    · simp
    obtain ⟨⟨o, m₁⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rcases o with why | ⟨len, more⟩ <;> rw [logOf, e1]
    · cases e
      exact ⟨closes (r.shrink _ (entry_refused (inv r).apart e1)), fun out c => by cases c⟩
    · obtain ⟨r', h⟩ := ih (r.entry P A _ len more m₁ rfl e1) e
      refine ⟨by rwa [List.append_assoc], fun out c => ?_⟩
      rw [h out c, List.reverse_append, List.flatMap_append, events_bytes (inv r).apart e1, List.append_assoc]

section
variable {φ ψ : Type} (g : φ → ψ)
theorem map_bind (m : Memory φ) (x key : Ident) (d : Prop) : (m.map g).bind x key d = ((m.bind x key d).1.map g, (m.bind x key d).2) := by
  have (o : Option ℕ) : o.elim (m.map g, False) (fun i => (if d then (m.map g).erase i else (m.map g).put i (.bound key), True)) =
      ((o.elim (m, False) fun i => (if d then m.erase i else m.put i (.bound key), True)).1.map g,
        (o.elim (m, False) fun i => (if d then m.erase i else m.put i (.bound key), True)).2) := by
    rcases o with _ | i
    · rfl
    · simp only [Option.elim_some]; split <;> rfl
  exact this _
theorem map_binds (key : Ident) (void : Prop) (l : List (Ident × ℕ)) (m : Memory φ) (t : Prop) :
    Memory.binds key void l (m.map g, t) = ((Memory.binds key void l (m, t)).1.map g, (Memory.binds key void l (m, t)).2) := by
  induction l generalizing m t with
  | nil => rfl
  | cons y l ih =>
    simp only [Memory.binds, List.foldl_cons, map_bind] at ih ⊢
    exact ih _ _
theorem map_ready (o : items.Order) (d : Bytes) (m : Memory φ) (x : items.Attempt × ℕ) :
    Memory.ready o d (m.map g) x = (Memory.ready o d m x).map g := by
  rw [Memory.ready_eq, Memory.ready_eq, map_binds]
  dsimp only
  split <;> simp [Memory.map, Memory.fresh, Opened.map]
theorem map_pass (m : Memory φ) (o : items.Order) (made : items.Made) : (m.map g).pass o made = (m.pass o made).map g := by
  have : ∀ (l : List (items.Attempt × ℕ)) (m : Memory φ), l.foldl (Memory.ready o (bytes made.digest.val)) (m.map g) =
      (l.foldl (Memory.ready o (bytes made.digest.val)) m).map g := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons y l ih => intro m; rw [List.foldl_cons, map_ready, ih, List.foldl_cons]
  unfold Memory.pass
  dsimp only
  rw [show (⟨(m.map g).items ++ _, (m.map g).attempts⟩ : Memory ψ) = Memory.map ⟨m.items ++ _, m.attempts⟩ g from rfl, this]
  rfl
end

theorem logged_holds : Logged := by
  intro P log p r
  refine ⟨fun A b x m' e => ?_, fun pl => ⟨fun c => ?_, fun o made ho nd fresh e => ?_⟩⟩
  · unfold Signer.signs at e
    dsimp only at e
    split at e
    · rw [if_pos ‹_›]; simpa using entries_run 256 r e
    · cases e; rw [if_neg ‹_›]; exact ⟨closes r, fun out c => by cases c⟩
  · rw [memory_eq_map] at r ⊢
    rcases c with s | e
    · exact r.shrink _ ⟨(Memory.map_apart ..).2 s.1, s.2.1, List.map_subset _ s.2.2⟩
    · rw [e, ← Memory.map_closeFlights]
      have : (memory id P.pool).withdrawn.map flying = ((memory id P.pool).map flying).withdrawn := by
        simp [Memory.withdrawn, Memory.map, Opened.map, Function.comp_def]
      rw [this]; exact closes r.withdraw
  · rw [memory_eq_map] at r ⊢
    rw [e, ← map_pass]; exact r.pass o made ho nd fresh

theorem stops_holds : Stops := by
  intro P m i f b s passes h a ha
  dsimp only
  intro e
  have gone : a.key ∉ (m.close i).keys := Memory.close_key h ha
  unfold Signer.reply
  dsimp only
  rw [e]
  refine ⟨fun no x ok => ?_, fun x last len ex bad => ?_⟩
  · subst no
    generalize (if P.share.group.profile.stages.val < f.sent then _ else _ : ℕ) = n at ok ⊢
    revert ok
    dsimp only
    split
    · intro ok; cases ok
    split
    · exact fun _ => gone
    split
    · intro ok; cases ok
    split
    · exact fun _ => gone
    · intro ok; cases ok
  · rw [if_pos last, if_neg (not_lt.2 len)]
    dsimp only
    rw [if_neg (not_le.2 last), ex]
    exact if_neg bad

end Refine.NunatakCores.Proof.Runs
