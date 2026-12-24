import Moulin.UDef
import Moulin.JStepE
import Moulin.JCoinsA
/-! The record keeps its relation to the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {s s' : Shadow} {t t' t₁ : RWorld K} {b b' : BK} {u L : Lim} {U : Setup} {past : List (Past Lang.Store)}
  {on : RProc K → Prop}

def NoReply : RCmd K → Prop | .reply .. => False | _ => True
abbrev Still (t t' : RWorld K) : Prop := Ty.Step t (fun _ => False) (.quiet, t')
theorem Ty.Step.calm {a : RAns K} (h : Ty.Step t (fun _ => False) (a, t')) : Still t t' := ⟨h.marks, h.keeps, h.filed, h.log, h.disk, h.wrote, nofun⟩
theorem Still.disk_eq (h : Still t t') : t'.disk = t.disk := h.disk.resolve_right fun ⟨_, _, a, _⟩ => a
theorem Still.then {a : RAns K} (h : Still t t₁) (k : Ty.Step t₁ on (a, t')) : Ty.Step t on (a, t') :=
  ⟨fun _ x => k.marks (h.marks x), fun p _ x => k.keeps p (h.keeps p x), k.filed, fun _ x => k.log (h.log x), h.disk_eq ▸ k.disk,
    fun _ _ _ x => (k.wrote _ _ _ x).elim (fun x => (h.wrote _ _ _ x).imp id fun ⟨_, a⟩ => a.elim) .inr, k.report⟩
theorem Ty.Step.then {a : RAns K} (k : Ty.Step t on (a, t₁)) (h : Still t₁ t') : Ty.Step t on (a, t') :=
  ⟨fun _ x => h.marks (k.marks x), fun p _ x => h.keeps p (k.keeps p x), h.filed, fun _ x => h.log (k.log x),
    k.disk.imp (h.disk_eq.trans ·) fun ⟨P, d, a, ⟨b, rid, hd, i, n, c, e⟩, f⟩ => ⟨P, d, a, ⟨b, rid, hd, i, n, c, h.log e⟩, h.disk_eq.trans f⟩,
    fun _ _ _ x => (h.wrote _ _ _ x).elim (k.wrote _ _ _) fun ⟨_, a⟩ => a.elim,
    fun _ _ _ _ x => let ⟨P, a, b, d, c, e, f, g, rid, hd, i, n, u, v⟩ := k.report _ _ _ _ x
      ⟨P, a, h.marks b, d, h.keeps _ c, e, f, g, rid, hd, i, n, u, h.log v⟩⟩
theorem play_ask {α : Type} {c : RCmd K} {k : RAns K → RC α} {r} (g : Gives Ω (playR codec L U E (.ask c k) t b) r) :
    ∃ a t₁ b₁, Gives Ω ((rctrl U L.cap E L.n false t c).via (boxP codec L.k L.r) b) ((a, t₁), b₁) ∧ Gives Ω (playR codec L U E (k a) t₁ b₁) r := by
  unfold playR at g
  rw [Prog.via, via_bind'] at g
  obtain ⟨⟨⟨a, t₁⟩, b₁⟩, g1, g2⟩ := Gives.bind_iff.1 g
  exact ⟨a, t₁, b₁, g1, g2⟩
theorem play_bind {α β : Type} {T : RC α} {f : α → RC β} {r} (g : Gives Ω (playR codec L U E (T.bind f) t b) r) :
    ∃ a t₁ b₁, Gives Ω (playR codec L U E T t b) ((a, t₁), b₁) ∧ Gives Ω (playR codec L U E (f a) t₁ b₁) r := by
  unfold playR at g
  rw [via_bind', via_bind'] at g
  obtain ⟨⟨⟨a, t₁⟩, b₁⟩, g1, g2⟩ := Gives.bind_iff.1 g
  exact ⟨a, t₁, b₁, g1, g2⟩
theorem one_step {c : RCmd K} (hc : NoReply c) (I : Filed t) {a} (g : Gives Ω ((rctrl U L.cap E L.n false t c).via (boxP codec L.k L.r) b) ((a, t'), b')) :
    Ty.Step t on (a, t') := all_gives (ctrl_all L.n false I c fun _ _ _ _ _ e => by subst e; exact hc.elim) g
theorem play_calm {α : Type} {T : RC α} (h : Asks NoReply T) (I : Filed t) {a} (g : Gives Ω (playR codec L U E T t b) ((a, t'), b')) : Still t t' := by
  induction T generalizing t b with
  | ret x => cases g; exact same I
  | ask c k ih =>
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
    have := one_step (on := fun _ => False) h.1 I g1
    exact this.calm.then (ih a (h.2 a) this.filed g2)
  | coin d k ih => exact g.elim
theorem give_calm : ∀ {l : List (RCmd K)}, (∀ c ∈ l, NoReply c) → ∀ {t b}, Filed t → ∀ {a}, Gives Ω (playR codec L U E (give l) t b) ((a, t'), b') →
    Ty.Step t on (a, t')
  | [], _, _, _, I, _, g => by cases g; exact same I
  | [c], h, _, _, I, _, g => by
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
    cases g2; exact one_step (h c List.mem_cons_self) I g1
  | c :: c' :: l, h, _, _, I, _, g => by
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
    have := one_step (on := fun _ => False) (h c List.mem_cons_self) I g1
    exact this.calm.then (give_calm (fun x m => h x (List.mem_cons_of_mem _ m)) this.filed g2)
theorem give_step {f : Face} {p : Party} {j : Nat} {e : Entry} {inp msg : Bytes} {rp : RProc K} (I : Filed t) (hp : t.procs[j]? = some rp)
    (hl : rp.hd.kind = .keygen → ∀ cs, rp.cs = some cs → 22 ≤ cs.length) {a}
    (g : Gives Ω (playR codec L U E (give (cmds U f p j e inp msg)) t b) ((a, t'), b')) : Ty.Step t (· = rp) (a, t') := by
  by_cases he : e = .step
  · subst he
    simp only [cmds] at g
    split at g
    · obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
      cases g2
      exact all_gives (ctrl_all L.n false I _ fun _ _ _ _ P e x => by cases e; rw [hp] at x; cases x; exact ⟨rfl, hl⟩) g1
    · cases g; exact same I
  · refine give_calm (fun c m => ?_) I g
    cases e <;> simp only [cmds, stepCmds] at m <;> (repeat' split at m) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;>
      first | exact absurd rfl he | (subst m; trivial)

theorem asks_bind {Q A α β : Type} {p : Q → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : Asks p T) (k : ∀ a, Asks p (f a)) :
    Asks p (T.bind f) := by
  induction T with
  | ret a => exact k a
  | ask q g ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d g ih => exact fun a => ih a (h a)
theorem asks_askR (p : XQ) : Asks NoReply (askR E pad p) := by
  unfold askR
  cases Orc.answer id E pad p with
  | inl y => trivial
  | inr z =>
    simp only [Sum.elim_inr]
    split
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact fun b => b.elim
theorem asks_seen {α β : Type} (T : Orc α) (f : α → β) : Asks NoReply ((onto (askR E pad) T).map f) :=
  asks_bind (Blk.asks_onto _ asks_askR T) fun _ => trivial
theorem asks_give : ∀ {l : List (RCmd K)}, (∀ c ∈ l, NoReply c) → Asks NoReply (give l)
  | [], _ => trivial
  | [c], h => ⟨h c List.mem_cons_self, fun _ => trivial⟩
  | c :: _ :: _, h => ⟨h c List.mem_cons_self, fun _ => asks_give fun x m => h x (List.mem_cons_of_mem _ m)⟩
theorem asks_red (c : Cmd XQ) (hc : ∀ n e inp msg, c ≠ .call n e inp msg) : Asks NoReply (red code room W U E pad s c) := by
  cases c with
  | xof p => exact asks_bind (asks_askR p) fun _ => trivial
  | make p =>
    simp only [red]; split
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | exact asks_seen ..⟩
    · trivial
  | claim p ek =>
    simp only [red]; split
    · exact asks_bind (asks_give fun c m => by split at m <;> simp at m; subst m; trivial) fun _ => trivial
    · trivial
  | start p e other x y inp coins =>
    simp only [red]; split
    · split
      · refine asks_bind ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩ fun _ =>
          asks_bind (asks_give fun c m => ?_) fun _ => asks_seen ..
        obtain ⟨z, -, m⟩ := List.mem_flatMap.1 m
        rcases List.mem_append.1 m with m | m
        · split at m <;> simp at m; subst m; trivial
        · cases List.mem_singleton.1 m; trivial
      · trivial
    · trivial
  | call n e inp msg => exact absurd rfl (hc n e inp msg)
  | copy n kg =>
    simp only [red]; split
    · split
      · exact asks_bind (asks_give fun c m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial) fun _ => trivial
      · trivial
    · trivial
  | hear p inp =>
    simp only [red]; split
    · exact asks_bind (asks_give fun c m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial) fun _ => asks_seen ..
    · trivial

theorem keys_red (c : Cmd XQ) (hc : ∀ n e inp msg, c ≠ .call n e inp msg) : SK.All (fun r => r.2.keys = s.keys) (red code room W U E pad s c) := by
  cases c with
  | xof p => exact SK.All.bind' _ fun _ => rfl
  | make p =>
    simp only [red]; split
    · exact fun a => by cases a <;> first | exact fun b => b.elim | exact SK.All.bind' _ fun _ => rfl
    · exact rfl
  | claim p ek =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => rfl
    · exact rfl
  | start p e other x y inp coins =>
    simp only [red]; split
    · split
      · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => rfl
      · exact rfl
    · exact rfl
  | call n e inp msg => exact absurd rfl (hc n e inp msg)
  | copy n kg =>
    simp only [red]; split
    · split
      · exact SK.All.bind' _ fun _ => rfl
      · exact rfl
    · exact rfl
  | hear p inp =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => rfl
    · exact rfl
theorem play_all {α : Type} {p : α → Prop} {T : RC α} (h : SK.All p T) {a} (g : Gives Ω (playR codec L U E T t b) ((a, t'), b')) : p a :=
  all_gives (all_via h t) g

theorem RidOf.mono {P : Proc Lang.Store} {d : RDisk} (h : RidOf Ω W t P d) (l : t.log ⊆ t'.log) : RidOf Ω W t' P d := fun g =>
  let ⟨c, i, hd, j, n, o⟩ := h g; ⟨c, i, hd, j, n, l o⟩
/-- Old entries keep their clauses. -/
theorem Extra.step {a : RAns K} {keys keys' : List Key} (x : Extra code W Ω keys t past) (k : Ty.Step t on (a, t')) {l : List (Past Lang.Store)}
    (h1 : ∀ v ∈ l, ∀ y pk, v.Reports (codeMachine code) y pk → Honest W v.P.who ∧ ∃ nm k, y = bytesOf nm ∧ pk = Key.pk k ∧
      (party v.P.who, nm) ∈ t'.marks ∧ ∃ d ∈ t'.disk (party v.P.who), d.name = nm ∧ d.key = k ∧ OldOf v.P d ∧ RidOf Ω W t' v.P d)
    (h2 : ∀ hd p k, .wrote hd p k ∈ t'.log → hd.kind = .keygen → .wrote hd p k ∈ t.log ∨
      ∃ x ∈ l, x.P.task.e = .keygen ∧ ∃ z ∈ x.wrote, keyIn z = k.pk ++ encQ k.t)
    (h3 : ∀ x ∈ l, ∀ z ∈ x.wrote, ∃ d ∈ t'.disk (party x.P.who), nameIn z = bytesOf d.name ∧ keyIn z = d.key.pk ++ encQ d.key.t ∧
      OldOf x.P d ∧ RidOf Ω W t' x.P d)
    (h4 : ∀ P, on P → ∃ i, Honest W i ∧ P.p = party i)
    (h5 : ∀ k ∈ keys', (∃ k' ∈ keys, k'.pk = k.pk) ∨ ∃ x ∈ l, ∃ y, x.P.task.e = .keygen ∧ x.Reports (codeMachine code) y k.pk) :
    Extra code W Ω keys' t' (l ++ past) where
  filed := k.filed
  reports v m y pk r := (List.mem_append.1 m).elim (h1 v · y pk r) fun m =>
    let ⟨a, nm, z, b, c, d, e, f, g, i, j, o⟩ := x.reports v m y pk r; ⟨a, nm, z, b, c, k.marks d, e, k.keeps _ f, g, i, j, o.mono k.log⟩
  made hd p z m c := (h2 hd p z m c).elim (fun m => let ⟨v, a, b⟩ := x.made hd p z m c; ⟨v, List.mem_append_right _ a, b⟩)
    fun ⟨v, a, b⟩ => ⟨v, List.mem_append_left _ a, b⟩
  wrote v m z mz := (List.mem_append.1 m).elim (h3 v · z mz) fun m => let ⟨d, a, b, c, e, f⟩ := x.wrote v m z mz
    ⟨d, k.keeps _ a, b, c, e, f.mono k.log⟩
  own p d m := by
    rcases k.disk with e | ⟨P, d', o, -, e⟩ <;> rw [show t'.disk = _ from e] at m
    · exact x.own p d m
    · by_cases c : p = P.p
      · exact c ▸ h4 P o
      · exact x.own p d ((if_neg c : E2E.upd t.disk P.p _ p = t.disk p) ▸ m)
  keys z m := (h5 z m).elim (fun ⟨z', m, e⟩ => let ⟨v, a, b⟩ := x.keys z' m; ⟨v, List.mem_append_right _ a, e ▸ b⟩)
    fun ⟨v, a, b⟩ => ⟨v, List.mem_append_left _ a, b⟩
theorem Extra.calm {keys : List Key} (x : Extra code W Ω keys t past) (k : Still t t') {l : List (Past Lang.Store)}
    (h : ∀ v ∈ l, v.wrote = [] ∧ ∀ y pk, ¬ v.Reports (codeMachine code) y pk) : Extra code W Ω keys t' (l ++ past) :=
  x.step k (fun v m y pk r => absurd r ((h v m).2 y pk)) (fun _ _ _ m _ => .inl ((k.wrote _ _ _ m).resolve_right fun ⟨_, a⟩ => a))
    (fun v m z mz => by rw [(h v m).1] at mz; cases mz) nofun fun z m => .inl ⟨z, m, rfl⟩
end Threshold.Moulin
