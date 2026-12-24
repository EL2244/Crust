import Model.S2.SpBase
namespace E2E.S2.Sp.St
open MM Fields Classical Skel Skel.Dist E2E.RO
open E2E.TR (GK SB isVal kst)
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT

section laws
variable {α β γ δ : Type}
theorem supp_pure' (x : α) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide⟩
theorem supp_bind' {d : Dist α} {k : α → Dist β} {x : α} {y : β} (h : d.Supp x) (h' : (k x).Supp y) : (d.bind k).Supp y :=
  let ⟨w, a, b⟩ := h; let ⟨w', a', b'⟩ := h'
  ⟨w * w', List.mem_flatMap.2 ⟨_, a, List.mem_map.2 ⟨_, a', rfl⟩⟩, Rat.mul_pos b b'⟩
def Cp (S : α → β → Prop) (d : Dist α) (d' : Dist β) : Prop :=
  ∀ (F : α → Rat) (F' : β → Rat), (∀ a b, d.Supp a → d'.Supp b → S a b → F a = F' b) → d.E F = d'.E F'
theorem Cp.pure {S : α → β → Prop} {a : α} {b : β} (h : S a b) : Cp S (.pure a) (.pure b) := fun F F' H => by
  rw [E_pure, E_pure]; exact H a b (supp_pure' a) (supp_pure' b) h
theorem Cp.same (d : Dist α) : Cp Eq d d := fun _ _ H => E_congr_supp fun x hx => H x x hx hx rfl
theorem Cp.bind {S : α → β → Prop} {T : γ → δ → Prop} {d : Dist α} {d' : Dist β} {k : α → Dist γ} {k' : β → Dist δ} (h : Cp S d d')
    (hk : ∀ a b, S a b → Cp T (k a) (k' b)) : Cp T (d.bind k) (d'.bind k') := fun F F' H => by
  rw [E_bind, E_bind]
  exact h _ _ fun a b sa sb s => hk a b s F F' fun x y sx sy t => H x y (supp_bind' sa sx) (supp_bind' sb sy) t
end laws

variable {K : Kem1} [Tb K] {α : Type} {R : α → α → Prop}
def PB (R : α → α → Prop) (P P' : KP K α) : Prop :=
  ∀ (st : KStep K) (k : KS K), Cp (fun a b => R a.1 b.1 ∧ a.2 = b.2) (P.run st k) (P'.run st k)
theorem PB.ret {a b : α} (h : R a b) : PB (K := K) R (.ret a) (.ret b) := fun _ _ => .pure ⟨h, rfl⟩
theorem PB.coin2 {β γ : Type} {S : β → γ → Prop} {d : Dist β} {d' : Dist γ} {k : β → KP K α} {k' : γ → KP K α} (h : Cp S d d')
    (hk : ∀ a b, S a b → PB R (k a) (k' b)) : PB R (.coin d k) (.coin d' k') := fun st s => h.bind fun a b e => hk a b e st s
theorem PB.coin {β : Type} {d : Dist β} {k k' : β → KP K α} (hk : ∀ a, PB R (k a) (k' a)) : PB R (.coin d k) (.coin d k') :=
  .coin2 (.same d) fun a _ e => e ▸ hk a
theorem PB.fail : PB (K := K) R Prog.fail Prog.fail := .coin fun a => a.elim
theorem PB.ask {q} {k k' : KemA K.toKem → KP K α} (hk : ∀ a, PB R (k a) (k' a)) : PB R (.ask q k) (.ask q k') :=
  fun st s => (Cp.same (st s q)).bind fun a _ e => e ▸ hk a.1 st a.2
theorem PB.ite {p : Prop} [Decidable p] {a b a' b' : KP K α} (h : p → PB R a a') (h' : ¬ p → PB R b b') :
    PB R (if p then a else b) (if p then a' else b') := by
  split
  · exact h ‹_›
  · exact h' ‹_›

def wp (s : ISt K) (p : Table (GK K) Big) : ISt K := { s with priv := p }
def Ag (A B : GK K → Option Big) (p p' : Table (GK K) Big) : Prop :=
  (∀ k : GK K, ¬ isW k.2 → look p k = look p' k) ∧ ∀ k : GK K, isW k.2 → look p k = A k ∧ look p' k = B k
variable {A B : GK K → Option Big} {s : ISt K} {p : Table (GK K) Big}
theorem Ag.cons {p' : Table (GK K) Big} (H : Ag A B p p') {k : GK K} (hk : ¬ isW k.2) (b : Big) : Ag A B ((k, b) :: p) ((k, b) :: p') :=
  ⟨fun x hx => by rw [SB.look_cons, SB.look_cons, H.1 x hx], fun x hx => by
    have e : k ≠ x := fun e => hk (e ▸ hx)
    rw [SB.look_cons, SB.look_cons, if_neg e, if_neg e]; exact H.2 x hx⟩
abbrev C1 (A B : GK K → Option Big) (R : α → α → Prop) (f f' : ISt K → KP K α) : Prop :=
  ∀ s p, Ag A B p s.priv → PB R (f (wp s p)) (f' s)
abbrev C2 {X : Type} (A B : GK K → Option Big) (R : α → α → Prop) (f f' : ISt K → X → KP K α) : Prop :=
  ∀ s p x, Ag A B p s.priv → PB R (f (wp s p) x) (f' s x)
def Fine (A B : GK K → Option Big) (k : GK K) : Prop := ¬ isW k.2 ∨ (A k ≠ none ∧ A k = B k)

theorem w_priv : (wp s p).priv = p := rfl
theorem w_ro : (wp s p).ro = s.ro := rfl
theorem w_encs : (wp s p).encs = s.encs := rfl
theorem w_made : (wp s p).made = s.made := rfl
theorem w_pend : (wp s p).pend = s.pend := rfl
theorem w_oldest : (wp s p).oldest = s.oldest := rfl
theorem w_name : (wp s p).name = s.name := rfl
theorem w_bytes : (wp s p).bytes = s.bytes := funext fun n => by cases n <;> rfl
theorem w_vals : (wp s p).vals = s.vals := funext fun l => by unfold ISt.vals; rw [w_bytes]
theorem w_own : own (wp s p) = own s := funext fun c => by cases c <;> rfl
theorem w_record (c b) : record (wp s p) c b = wp (record s c b) p := by unfold record; split <;> rfl
theorem record_priv (c b) : (record s c b).priv = s.priv := by unfold record; split <;> rfl
theorem w_known (H : Ag A B p s.priv) : (wp s p).Known = s.Known := by
  funext th i w x
  unfold ISt.Known
  rw [w_priv, H.1 (x.2, .vtag x.1 i th w) id]
theorem w_tagOf (H : Ag A B p s.priv) : (wp s p).tagOf = s.tagOf := by
  funext th i w x
  obtain ⟨j, n⟩ := x
  cases n <;> first | rfl | (simp only [ISt.tagOf]; rw [w_priv, H.1 (_, .vtag j i th w) id])
theorem w_due (H : Ag A B p s.priv) : (wp s p).due = s.due := by unfold ISt.due; rw [w_bytes, w_known H]; rfl
theorem w_waiting (th i w) : (wp s p).waiting th i w = s.waiting th i w := by unfold ISt.waiting; rw [w_bytes]; rfl
theorem own_snd {v c} {x : GK K} (h : own s (.key v c) = some x) : x.2 = c := by
  obtain ⟨n, _, e⟩ := Option.map_eq_some_iff.1 h; rw [← e]
theorem fine_key {v c} (hc : ¬ isW c) : ∀ x, own s (.key v c) = some x → Fine A B x := fun _ h => .inl (own_snd h ▸ hc)

theorem under_pb (H : Ag A B p s.priv) {n c} (hk : Fine A B (n, c)) {f f'} (h : C2 A B R f f') :
    PB R ((wp s p).under n c f) (s.under n c f') := by
  have e : look p (n, c) = look s.priv (n, c) := by
    by_cases w : isW c
    · rw [(H.2 (n, c) w).1, (H.2 (n, c) w).2]; exact (hk.resolve_left fun z => z w).2
    · exact H.1 _ w
  unfold ISt.under
  refine .coin2 (S := fun r r' => r.1 = r'.1 ∧ Ag A B r.2 r'.2) ?_ fun r r' z => z.1 ▸ h { s with priv := r'.2 } r.2 r.1 z.2
  unfold lazy
  rw [w_priv, e]
  cases e' : look s.priv (n, c) with
  | some b => exact .pure ⟨rfl, H⟩
  | none =>
    have w : ¬ isW c := fun w => (hk.resolve_left fun z => z w).1 (by rw [← (H.2 (n, c) w).1, e, e'])
    exact (Cp.same _).bind fun a _ z => z ▸ .pure ⟨rfl, H.cons (k := (n, c)) w a⟩
theorem callG_pb (H : Ag A B p s.priv) (c : Call K) (hk : ∀ x, own s c = some x → Fine A B x) {f f'} (h : C2 A B R f f') :
    PB R ((wp s p).callG c f) (s.callG c f') := by
  unfold ISt.callG
  rw [w_own, w_ro]
  split
  · exact under_pb H (hk _ ‹_›) h
  · exact h _ _ _ H
  · refine .coin fun b => .ite (fun _ => .fail) fun _ => ?_
    rw [w_record]; exact h _ _ _ (record_priv (s := s) c b ▸ H)
theorem half_pb (H : Ag A B p s.priv) (n) {c} (hc : ¬ isW c) {f f'} (h : C2 A B R f f') :
    PB R ((wp s p).halfG n c f) (s.halfG n c f') := by
  cases n with
  | val v => exact callG_pb H _ (fine_key hc) fun s p x H => h s p _ H
  | _ => exact h _ _ _ H
theorem reveal_pb (l) (H : Ag A B p s.priv) {f f'} (h : C1 A B R f f') : PB R (ISt.reveal l (wp s p) f) (ISt.reveal l s f') := by
  induction l generalizing s with
  | nil => exact h s p H
  | cons x l ih => exact .ite (fun _ => .fail) fun _ => ih (s := { s with opened := x :: s.opened }) H
theorem expose_pb (H : Ag A B p s.priv) (n) {f f'} (h : C1 A B R f f') : PB R ((wp s p).expose n f) (s.expose n f') := by
  unfold ISt.expose
  rw [w_bytes]
  exact .ite (fun _ => h s p H) fun _ => .coin fun y => reveal_pb _ H h
theorem exposeAll_pb (l) (H : Ag A B p s.priv) {f f'} (h : C1 A B R f f') : PB R (ISt.exposeAll l (wp s p) f) (ISt.exposeAll l s f') := by
  induction l generalizing s p with
  | nil => exact h s p H
  | cons x l ih => exact expose_pb H x fun s p H => ih H
theorem tie_pb (H : Ag A B p s.priv) (a b) {f f'} (h : C2 A B R f f') : PB R ((wp s p).tie a b f) (s.tie a b f') := by
  unfold ISt.tie
  rw [w_bytes]
  refine .ite (fun _ => h s p _ H) fun _ => .ite (fun _ => .coin fun d => ?_) fun _ =>
    expose_pb H a fun s p H => expose_pb H b fun s p H => ?_
  · exact h { s with link := (b, (s.root a).1, xorB (s.root a).2 (bytesOf d)) :: s.link } p _ H
  · rw [w_bytes]; exact h s p _ H
theorem tieAll_pb (l) (H : Ag A B p s.priv) {f f'} (h : C2 A B R f f') : PB R (ISt.tieAll l (wp s p) f) (ISt.tieAll l s f') := by
  induction l generalizing s p f f' with
  | nil => exact h s p _ H
  | cons x l ih => exact tie_pb H _ _ fun s p d H => ih H fun s p r H => h s p _ H
theorem comps_pb (th i w l) (H : Ag A B p s.priv) {f f'} (h : C2 A B R f f') :
    PB R (ISt.compsG th i w l (wp s p) f) (ISt.compsG th i w l s f') := by
  induction l generalizing s p f f' with
  | nil => exact h s p _ H
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact callG_pb H _ (fine_key id) fun s p a H => ih H fun s p r H => h s p _ H
      | exact ih H fun s p r H => h s p _ H
theorem unlock_pb (cd) (H : Ag A B p s.priv) (n) {f f'} (h : C1 A B R f f') : PB R ((wp s p).unlock cd n f) (s.unlock cd n f') := by
  cases n with
  | vk th i w ids l =>
    unfold ISt.unlock
    simp only [w_tagOf H]
    refine exposeAll_pb _ H fun s' p' H' => .ite (fun _ => .fail) fun _ => ?_
    rw [w_vals]
    exact h { s' with opened := _ :: s'.opened, ro := _ ++ s'.ro } p' H'
  | _ => exact h s p H
theorem unlockAll_pb (cd l) (H : Ag A B p s.priv) {f f'} (h : C1 A B R f f') :
    PB R (ISt.unlockAll cd l (wp s p) f) (ISt.unlockAll cd l s f') := by
  induction l generalizing s p with
  | nil => exact h s p H
  | cons x l ih => exact unlock_pb cd H x fun s p H => ih H
theorem send_pb (cd) (H : Ag A B p s.priv) (n) {c} (hc : ¬ isW c) {f f'} (h : C2 A B R f f') :
    PB R ((wp s p).send cd n c f) (s.send cd n c f') := by
  unfold ISt.send
  rw [w_priv, H.1 (n, c) hc]
  cases look s.priv (n, c) with
  | some x => exact h s p _ H
  | none =>
    refine .coin fun x => reveal_pb (s := { s with priv := ((n, c), x) :: s.priv }) _ (H.cons (k := (n, c)) hc x) fun s p H => ?_
    rw [w_due H]; exact unlockAll_pb cd _ H fun s p H => h s p x H
theorem sendAll_pb (cd l) (hl : ∀ x ∈ l, ¬ isW (Prod.snd x)) (H : Ag A B p s.priv) {f f'} (h : C1 A B R f f') :
    PB R (ISt.sendAll cd l (wp s p) f) (ISt.sendAll cd l s f') := by
  induction l generalizing s p with
  | nil => exact h s p H
  | cons x l ih =>
    exact send_pb cd H _ (hl x List.mem_cons_self) fun s p _ H => ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) H
theorem tags_plain (l : List (KN K)) : ∀ x ∈ l.flatMap ISt.secretTags, ¬ isW x.2 := fun x hx => by
  obtain ⟨n, _, m⟩ := List.mem_flatMap.1 hx
  cases n with
  | vk th i w ids u =>
    obtain ⟨y, _, e⟩ := List.mem_filterMap.1 m
    split at e
    · cases e
    · cases e; exact id
  | _ => exact absurd m List.not_mem_nil

end E2E.S2.Sp.St
