import Sylvanite.Proof.Math.Passwords.RaidLogCountB
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
/-! The invariant of the raid that ties the record to the game's counters. -/
namespace Sylvanite.Pw.Raid.Count
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden Harden.Stray
variable [Channel]

theorem mem_lookup {β} {l : List (Bytes × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

section
variable {Q : Type} {R : Q → Type} {α σ : Type} {c : Comp Q R α}
theorem along_zero {Tr : ∀ q, σ → R q → σ → Prop} {w fit P} (h : SP w fit P c 0) (hf : ∀ q s r t, Tr q s r t → fit q r)
    (I : σ → Prop) (hI : ∀ q s r t, w q = 0 → Tr q s r t → I s → I t) {s} (hs : I s) : Along Tr (fun _ => I) c s := by
  induction c generalizing s with
  | pure a => exact hs
  | query q k ih => exact fun r t e => ih r ((h.2 r (hf _ _ _ _ e)).mono fun _ => id) (hI _ _ _ _ (Nat.le_zero.1 h.1) e hs)
  | sample p k ih => exact fun b e => ih b (h b e) hs
end

/-! ### The service evaluates under its keys only -/
section
variable {σ : Type} (P : σ → Prop) (G : Key ℕ → Prop)
def TrG : ∀ q : Pw.Call ℕ Raid.St' (Key ℕ), σ → q.Ans → σ → Prop
  | .block _, s, _, t => P s → P t
  | .oprf (.evaluate k ..), s, _, t => G k → P s → P t
  | _, _, _, _ => True
variable {P G}
theorem g_hash {s} (h : P s) (n l fs) : Tri (TrG P G) (hash n l fs) s (fun _ => P) P :=
  (Tri.call _).map fun _ _ e => e h
theorem g_spend {s} (h : P s) (r n now full k c q) : Tri (TrG P G) (spend r n now full k c q) s (fun _ => P) P :=
  (g_hash h ..).bind fun _ _ h => (Tri.lift _ fun _ => h).step fun _ _ => (Tri.check _ fun _ => h).step fun _ _ => .pure' h
theorem g_answers {seen tag} (ws) (hw : ∀ w ∈ ws, G w.1) {s} (h : P s) :
    Tri (TrG P G) (answers seen tag ws) s (fun _ => P) P := by
  induction ws generalizing s with
  | nil => exact .pure' h
  | cons w ws ih =>
    obtain ⟨k, q, id, len⟩ := w
    have ih := fun {s} => ih (s := s) fun w m => hw w (.tail _ m)
    simp only [answers]
    split
    · exact (ih h).map fun _ _ e => e
    · refine (Tri.call _).bind fun r t e => ?_
      replace e : P t := e (hw _ (.head _)) h
      rcases r with _ | r
      · exact .pure' e
      dsimp only
      split_ifs
      exacts [.pure' e, (ih e).map fun _ _ e => e]
theorem g_mapM {ι α} {g : ι → Party ℕ Raid.St' (Key ℕ) α} {p : α → Prop} (l : List ι)
    (hg : ∀ i s, P s → Tri (TrG P G) (g i) s (fun a t => p a ∧ P t) P) {s} (h : P s) :
    Tri (TrG P G) (l.mapM g) s (fun o t => (∀ a ∈ o, p a) ∧ P t) P := by
  induction l generalizing s with
  | nil => exact .pure' ⟨by simp, h⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (hg i s h).bind fun _ _ e => (ih e.2).bind fun _ _ e' => .pure' ⟨List.forall_mem_cons.2 ⟨e.1, e'.1⟩, e'.2⟩
theorem g_serve {shape keys seen rates tenant msg now full q} (hk : ∀ k ∈ keys, G k.2) {s} (h : P s) :
    Tri (TrG P G) (serve shape keys seen rates tenant msg now full q) s (fun _ => P) P := by
  refine (Tri.lift _ fun _ => h).step fun ⟨_, kref, reqs⟩ _ => (Tri.lift _ fun _ => h).step fun tg _ => ?_
  unfold evaluate
  refine (g_mapM (p := fun w => G w.1) _ (fun a s h => (Tri.need _ fun _ => h).step fun k ek =>
    (Tri.need _ fun _ => h).step fun _ _ => (Tri.check _ fun _ => h).step fun _ _ => (g_hash h ..).bind fun _ _ e =>
      .pure' ⟨hk _ (mem_lookup ek), e⟩) h).bind fun w t ⟨hw, h⟩ => ?_
  have z : ∀ {t}, P t → Tri (TrG P G) (answers seen tg w >>= fun o =>
      if o.2 = [] then pure (o.1, o.2, q) else spend rates tg now full o.2.length true q >>= fun b => pure (o.1, o.2, b))
      t (fun _ => P) P := fun h => (g_answers w hw h).bind fun o t e => by
    split_ifs
    exacts [.pure' e, (g_spend e ..).bind fun _ _ e => .pure' e]
  simp only [pure_bind]
  split_ifs
  · simp only [discard, Functor.mapConst, Function.comp_def]
    exact Tri.bind (P := fun _ => P) ((g_spend h ..).map fun _ _ e => e) fun _ _ e => z e
  · exact z h
end

variable (pre : Bytes → Bytes) (π : Par)

structure JobOk (s : Site ℕ Raid.St' ℕ) (held : List (Option Bytes)) (j : Job Raid.St') : Prop where
  held : some j.p.record.kref ∈ held
  handle : j.p.record.handle.length = 32
  named : ∀ r st, j.kind = .named (some r) st → (j.p.record.kref, j.p.tag) ∈ s.exposed

structure J (s : Raid.Site ℕ Raid.St' ℕ) (v : St₃) : Prop where
  secrets : ∀ k ∈ s.secrets, Has v.1 k.2 k.1
  keys : ∀ k ∈ s.keys, v.1.held[k.2]? = some (some k.1)
  log : ∀ a ∈ v.1.answers, ∃ r, Has v.1 a.1.1 r ∧ (r, a.1.2) ∈ s.asked
  mine : ∀ m ∈ s.mine, v.1.started pre m.1 m.2.1 (pre m.2.2)
  used : ∀ u ∈ v.2.1.used, ∃ r, Has v.1 u.1 r ∧ (r, u.2) ∈ s.exposed
  cor : ∀ i ∈ v.1.corrupt, ∃ c ∈ s.corrupt, Has v.1 i c.1
  opened : ∀ o ∈ s.opened, o.handle.length = 32
  jobs : ∀ j, some j ∈ s.jobs → JobOk s v.1.held j
  made : ∀ m ∈ s.made, some m.kref ∈ v.1.held

variable {pre π} {shape : Bytes → Option Shape} {rates : Rate × Rate}

theorem prefix_get {α} {l l' : List α} (h : l <+: l') {i : ℕ} {a} (e : l[i]? = some a) : l'[i]? = some a := by
  obtain ⟨_, rfl⟩ := h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem Gen.has {s t i r} (h : Gen pre s t) (e : Has s.1 i r) : Has t.1 i r := prefix_get h.keys e
theorem Gen.trans {s t u} (h : Gen pre s t) (h' : Gen pre t u) : Gen pre s u :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, fun _ _ _ e => h'.3 _ _ _ (h.3 _ _ _ e),
    fun _ a b => h.4 _ a (h'.4 _ (h.2.subset a) b), h'.5.trans h.5, h'.6.trans h.6⟩
theorem JobOk.mono {s s' h h' j} (x : JobOk s h j) (a : h ⊆ h') (b : s.exposed ⊆ s'.exposed) :
    JobOk s' h' j := ⟨a x.1, x.2, fun _ _ e => b (x.3 _ _ e)⟩

/-- A call that may add to `asked` or `corrupt`. -/
theorem J.step {s v q r t} (h : J pre s v) (x : Step pre π q v r t) {ak co} (ha : s.asked ⊆ ak) (hc : s.corrupt ⊆ co)
    (nA : ∀ a, NewA q v r a → ∃ k, Has v.1 a.1.1 k ∧ (k, a.1.2) ∈ ak)
    (nC : ∀ i, NewC q i → ∃ c ∈ co, Has v.1 i c.1) : J pre { s with asked := ak, corrupt := co } t := by
  refine ⟨fun k m => x.gen.has (h.secrets k m), fun k m => prefix_get x.gen.held (h.keys k m), fun a m => ?_,
    fun a m => x.gen.started _ _ _ (h.mine a m), fun u m => ?_, fun i m => ?_, h.opened,
    fun j m => (h.jobs j m).mono x.gen.held.subset (List.Subset.refl _),
    fun m e => x.gen.held.subset (h.made m e)⟩
  · obtain ⟨k, a, b⟩ := (x.answers a m).elim (fun m => (h.log a m).imp fun _ e => ⟨e.1, ha e.2⟩) (nA a)
    exact ⟨k, x.gen.has a, b⟩
  · obtain ⟨k, a, b⟩ := h.used u (x.gen.used ▸ m)
    exact ⟨k, x.gen.has a, b⟩
  · obtain ⟨c, a, b⟩ := (x.corrupt i m).elim (fun m => (h.cor i m).imp fun _ e => ⟨hc e.1, e.2⟩) (nC i)
    exact ⟨c, a, x.gen.has b⟩

/-- Calls that evaluate or corrupt cost one. -/
def loud : Price := { corrupt := 1, eval := 1 }

theorem J.quiet {s v q r t} (h : J pre s v) (x : Step pre π q v r t) (hq : loud.of q = 0) : J pre s t := by
  refine h.step x (List.Subset.refl _) (List.Subset.refl _) ?_ ?_ <;>
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | (cases hq; done) | exact fun _ e => e.elim

theorem step_fit (q s r t) (h : Step pre π q s r t) : q.fit r := by
  rcases q with _ | _ | _ | _
  exacts [trivial, h.out, trivial, trivial]

variable (pre) in
/-- The invariant, and the growth since `v₀`. -/
def JG (s : Raid.Site ℕ Raid.St' ℕ) (v₀ v : St₃) : Prop := J pre s v ∧ Gen pre v₀ v

theorem JG.quiet {s v₀ v q r t} (h : JG pre s v₀ v) (x : Step pre π q v r t) (hq : loud.of q = 0) : JG pre s v₀ t :=
  ⟨h.1.quiet x hq, h.2.trans x.gen⟩

theorem quiet_tri {α} {c : Party ℕ Raid.St' ℕ α} {P} (hc : SpP loud P c 0) {s v₀ v} (h : JG pre s v₀ v) :
    Tri (Step pre π) c v (fun a t => P a ∧ JG pre s v₀ t) (JG pre s v₀) :=
  ⟨((along_zero hc.run step_fit (JG pre s v₀) (fun _ _ _ _ z e h => h.quiet e z) h).and
    (Along.of_sp hc.run step_fit)).mono fun r _ e => by cases r; exacts [e.1, ⟨e.2, e.1⟩]⟩

theorem send_j {s v₀ v} (h : JG pre s v₀ v) (tenant msg n) :
    Along (Step pre π) (fun o t => JG pre o.2 v₀ t ∧ ∃ a b c d, o.2 = { s with asked := a, calls := b, quota := c, cache := d })
      (s.send shape rates tenant msg n) v := by
  let P (x : List Ask × St₃) : Prop := JG pre { s with asked := x.1 } v₀ x.2 ∧ Gen pre v x.2
  refine (Along.sim (Tr := TrG P fun k => Has v.1 k.2 k.1) ?_ (g_serve (s := (s.asked, v)) ?_ ⟨h, .rfl' _⟩).run).bind ?_
  · intro q l u
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case block => exact fun _ _ e p => ⟨p.1.quiet e rfl, p.2.trans e.gen⟩
    case evaluate k tg rq =>
      refine fun r _ e g p => ⟨⟨p.1.1.step e ?_ (List.Subset.refl _) ?_ (fun _ e => e.elim), p.1.2.trans e.gen⟩,
        p.2.trans e.gen⟩
      · dsimp only; split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]
      · rintro a ⟨x, y⟩
        exact ⟨k.1, x ▸ p.2.has g, by simp [x, y]⟩
    all_goals exact fun _ _ _ => trivial
  · intro k hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 hk'
    exact h.1.secrets k (List.mem_of_getElem? e)
  rintro ⟨_ | ⟨out, fresh, q⟩, l⟩ t e
  all_goals
    have j := e.1.1
    exact ⟨⟨⟨j.1, j.2, j.3, j.4, j.5, j.6, j.7, fun x m => (j.8 x m).mono (List.Subset.refl _) (List.Subset.refl _),
      j.9⟩, e.1.2⟩, _, _, _, _, rfl⟩

theorem asks_j {s v₀ kref k tag x} (n : ℕ) {v} (h : JG pre s v₀ v) (hk : v.1.held[k]? = some (some kref)) :
    Tri (Step pre π) ((List.replicate n ()).mapM fun _ => ask shape (kref, k) tag x) v
      (fun o t => JG pre s v₀ t ∧ Gen pre v t ∧ ∃ reqs : List Bytes, reqs.length = n ∧ (∀ q ∈ reqs, q.length < 2 ^ 32) ∧
        o.map Prod.fst = reqs.map put32 ∧ ∀ q ∈ reqs, t.1.started pre kref tag (pre q)) (JG pre s v₀) := by
  induction n generalizing v with
  | zero => exact .pure' ⟨h, .rfl' _, [], rfl, by simp, rfl, by simp⟩
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons]
    refine Tri.bind (P := fun o t => JG pre s v₀ t ∧ Gen pre v t ∧ ∃ q, q.length < 2 ^ 32 ∧ o.1 = put32 q ∧
      t.1.started pre kref tag (pre q)) ?_ ?_
    · refine (Tri.need _ fun _ => h).step fun sh' _ => (Tri.call _).bind fun r t e => ?_
      have h' := h.quiet e rfl
      exact (Tri.need _ fun _ => h').step fun ⟨q, st⟩ er => (Tri.check _ fun _ => h').step fun _ l =>
        .pure' ⟨h', e.gen, q, by simpa using l, rfl, e.out _ er _ hk⟩
    · rintro o t ⟨h', g, q, l, eo, sq⟩
      refine (ih h' (prefix_get g.held hk)).bind ?_
      rintro os u ⟨h'', g', reqs, rfl, lt, e, st⟩
      exact .pure' ⟨h'', g.trans g', q :: reqs, rfl, List.forall_mem_cons.2 ⟨l, lt⟩, by simp [eo, e],
        List.forall_mem_cons.2 ⟨g'.started _ _ _ sq, st⟩⟩

variable (pre) in
/-- The first step has made the message. -/
def Made' (m : Bytes) (p : Waiting Raid.St') (t : St₃) : Prop :=
  some p.record.kref ∈ t.1.held ∧ p.record.handle.length = 32 ∧
    ∀ q ∈ ((readMsg.all m).toOption.map (·.2.2)).getD [], t.1.started pre p.record.kref p.tag (pre q)

theorem start_j {s v₀ v} {w : Web ℕ} (h : JG pre s v₀ v) (hw : ∀ k ∈ w.key :: w.older, k ∈ s.keys) (account x)
    {r : Record} (hr : r.handle.length = 32) {n} (hn : n = 1 ∨ n = 2) :
    Tri (Step pre π) (start shape w account x r n) v (fun o t => JG pre s v₀ t ∧ Made' pre o.1 o.2 t) (JG pre s v₀) := by
  refine (Tri.need _ fun _ => h).step fun k ek => (Tri.lift _ fun _ => h).step fun tg et =>
    (Tri.lift _ fun _ => h).step fun y ey => ?_
  have hk := h.1.keys _ (hw _ (mem_lookup ek))
  refine (asks_j n h hk).bind ?_
  rintro o t ⟨h', g, reqs, l, lt, e, st⟩
  refine .pure' ⟨h', List.mem_of_getElem? (prefix_get g.held hk), hr, ?_⟩
  have : readMsg.all (r.handle ++ y ++ (o.map Prod.fst).flatten) = .ok (r.handle, r.kref, reqs) := by
    rw [Parser.all_eq_ok, readMsg, List.append_assoc, Parser.bind_of_ok (take_append hr _),
      Parser.bind_of_ok (field8_eq_ok.2 ⟨y, ey, rfl⟩),
      Parser.bind_of_ok (requests_eq_ok.2 ⟨lt, by rw [e, List.append_nil], by rw [l]; exact hn.imp (⟨·, rfl⟩) id⟩)]
    rfl
  dsimp only
  rw [this]
  exact st

theorem hash_j {s v₀ v} (h : JG pre s v₀ v) {n} (hn : n ≤ 136) (l fs) :
    Tri (Step pre π) (hash n l fs) v (fun a t => a.length = n ∧ JG pre s v₀ t) (JG pre s v₀) :=
  (Tri.call _).map fun _ _ e => ⟨first_length hn _, h.quiet e rfl⟩

theorem enrolment_j {E : St₃ → Prop} {v} (h : E v) (k) : Tri (Step pre π) (enrolment shape k) v
    (fun n t => (n = 1 ∨ n = 2) ∧ t = v) E :=
  (Tri.need _ fun _ => h).step fun _ _ => .pure' ⟨by split_ifs <;> simp, rfl⟩

section
variable {s : Raid.Site ℕ Raid.St' ℕ} {v₀ v : St₃} {w : Web ℕ} (h : JG pre s v₀ v) (hw : ∀ k ∈ w.key :: w.older, k ∈ s.keys)
include h hw
theorem enrol_j (account pw sec) : Tri (Step pre π) (enrol shape w account pw (some sec)) v
    (fun o t => JG pre s v₀ t ∧ Made' pre o.1 o.2.1 t) (JG pre s v₀) :=
  Tri.step (p := fun _ => True) (.pure' ⟨trivial, rfl⟩) fun _ _ => (Tri.call (.rand 32)).bind fun _ _ e =>
    have h' := h.quiet e rfl
    (enrolment_j h' _).step fun _ hn => (hash_j h' (by decide) ..).bind fun _ _ x =>
      (start_j x.2 hw _ _ (by exact e.out) hn).bind fun _ _ y => .pure' y
theorem verify_j (account pw record) : Tri (Step pre π) (verify shape w account pw record) v
    (fun o t => JG pre s v₀ t ∧ Made' pre o.1 o.2.1 t) (JG pre s v₀) :=
  (hash_j h (by decide) ..).bind fun dh t x => Tri.step (p := fun r : Record => r.handle.length = 32) (by
      cases record
      · exact .pure' ⟨x.1, rfl⟩
      · exact (Tri.lift _ fun _ => x.2).mono fun _ _ e => ⟨(Record.read_eq_ok.1 e.1).1, e.2⟩)
    fun _ hr => (hash_j x.2 (by decide) ..).bind fun _ _ y => (start_j y.2 hw _ _ hr (.inl rfl)).bind fun _ _ z => .pure' z
theorem rekey_j {o : Opened} (ho : o.handle.length = 32) : Tri (Step pre π) (rekey shape w o) v
    (fun o t => JG pre s v₀ t ∧ Made' pre o.1 o.2.1 t) (JG pre s v₀) :=
  (enrolment_j h _).step fun _ hn => (Tri.need _ fun _ => h).step fun _ _ =>
    (start_j h hw _ _ ho hn).bind fun _ _ y => .pure' y
end

end Sylvanite.Pw.Raid.Count
