import DevicePrivacy.LedgerRules.StepReadBack
import DevicePrivacy.LedgerRules.AccountWordWrites
import LedgerRules.OrderTransport
import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Places of a view that hold bodies, signatures, account words; what the coalition holds is read off its view. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Criterion.AccountWord
variable {α β : Type} {R : α → β → Prop}
/-- place by place; each member of a set has a partner -/
inductive DL (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → DL R (.w x) (.w y)
  | n (k) : DL R (.n k) (.n k)
  | nil : DL R .nil .nil
  | cons {a a' b b'} : DL R a a' → DL R b b' → DL R (.cons a b) (.cons a' b')
  | set {d d'} (φ : Doc α → Doc β) : (∀ x ∈ d.toList, φ x ∈ d'.toList) → (∀ x ∈ d.toList, DL R x (φ x)) → DL R (.set d) (.set d')
theorem wire_toList (lt : α → α → Bool) : ∀ d : Doc α, (d.wire lt).toList = d.toList.map (·.wire lt) := by
  intro d; induction d <;> simp_all [Doc.wire, Doc.toList]
theorem unwire' {lt lt'} : ∀ d : Doc α, ∀ x ∈ d :: d.toList, ∀ y : Doc β, PR R (x.wire lt) (y.wire lt') → DL R x y := by
  intro d
  have two : ∀ {d : Doc α} {Q : Doc α → Prop}, Q d → ∀ x ∈ [d, d], Q x := fun q => by simpa using q
  induction d with
  | w => exact two fun y h => by cases y <;> cases h; exact .w ‹_›
  | n => exact two fun y h => by cases y <;> cases h; exact .n _
  | nil => exact all_one fun y h => by cases y <;> cases h; exact .nil
  | cons a b i j =>
    refine List.forall_mem_cons.2 ⟨fun y h => ?_, List.forall_mem_cons.2 ⟨i _ (.head _), fun x m => j x (.tail _ m)⟩⟩
    cases y <;> cases h; exact .cons (i _ (.head _) _ ‹_›) (j _ (.head _) _ ‹_›)
  | set d i =>
    refine two fun y h => ?_
    cases y <;> cases h
    rename_i y h
    obtain ⟨z, q, e1, e2⟩ := h.unlist
    have : ∀ x, ∃ x', x ∈ d.toList → x' ∈ y.toList ∧ DL R x x' := fun x => (Classical.em (x ∈ d.toList)).elim (fun m => by
      have : x.wire lt ∈ z.map (·.1) := e1 ▸ List.mem_mergeSort.2 (wire_toList lt d ▸ List.mem_map_of_mem m)
      obtain ⟨u, mu, e⟩ := List.mem_map.1 this
      have : u.2 ∈ y.toList.map (·.wire lt') := wire_toList lt' y ▸ List.mem_mergeSort.1 (dlist_inj e2 ▸ List.mem_map_of_mem mu :)
      obtain ⟨x', m', e'⟩ := List.mem_map.1 this
      exact ⟨x', fun _ => ⟨m', i x (.tail _ m) x' (e ▸ e' ▸ q u mu)⟩⟩) fun n => ⟨.nil, fun m => absurd m n⟩
    obtain ⟨φ, f⟩ := Classical.axiomOfChoice this
    exact .set φ (fun x m => (f x m).1) fun x m => (f x m).2
theorem unwire {lt lt' d d'} (h : PR R (Doc.wire lt d) (Doc.wire lt' d')) : DL R d d' := unwire' d d (.head _) d' h
theorem DL.mem {d d'} (h : DL R d d') : ∀ x ∈ d.toList, ∃ y ∈ d'.toList, DL R x y := by
  induction h with
  | nil => exact nofun
  | cons a _ _ j => exact List.forall_mem_cons.2 ⟨⟨_, .head _, a⟩, fun x m => let ⟨y, p, q⟩ := j x m; ⟨y, .tail _ p, q⟩⟩
  | w r => exact all_one ⟨_, .head _, .w r⟩ | n => exact all_one ⟨_, .head _, .n _⟩
  | set φ a b => exact all_one ⟨_, .head _, .set φ a b⟩
def flat : Doc α → Prop | .cons a b => flat a ∧ flat b | .set _ => False | _ => True
theorem DL.pr {d d'} (h : DL R d d') : flat d → PR R d d' := by
  induction h with
  | w r => exact fun _ => .w r | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun f => .cons (i f.1) (j f.2) | set => exact False.elim
theorem flat_list : ∀ {l : List (Doc α)}, flat (.list l) ↔ ∀ d ∈ l, flat d
  | [] => ⟨fun _ => nofun, fun _ => trivial⟩ | _ :: _ => by rw [Doc.list, flat, flat_list, List.forall_mem_cons]
theorem flat_ent (y) : flat (dEnt y : Doc α) := by
  simp only [dEnt, dBody, dHd, dl, Doc.ws, flat_list, flat, dn, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_self]

inductive Ent : Doc α → Doc α → Prop
  | send {r b t s z u x} : x ∈ s.toList → Ent (.cons r (.cons (.n b) (.cons (.w t) (.cons (.cons (.set s) z) u)))) x
  | block {t r b o s x} : .set s ∈ b.toList → x ∈ s.toList → Ent (.cons (.n t) (.cons r (.cons (.set b) (.cons (.set o) .nil)))) x
  | offer {t s z x} : x ∈ s.toList → Ent (.cons (.w t) (.cons (.set s) (.set z))) x
inductive Sig : Doc α → α × α → Prop
  | pressX {a b s x} : .ws [x.1, x.2] ∈ s.toList → Sig (.cons (.cons a b) (.set s)) x
  | plan {b p s x} : .ws [x.1, x.2] ∈ s.toList → Sig (.cons (.n b) (.cons p (.cons (.set s) .nil))) x
inductive Au : Doc α → α → Prop
  | host {a x y z} : Au (.cons (.w a) (.cons (.w x) (.cons (.w y) (.cons (.w z) .nil)))) a
  | plan {b x y a t u s} : Au (.cons (.n b) (.cons (.cons x (.cons y (.cons (.cons (.w a) t) u))) (.cons (.set s) .nil))) a
  | sig {d x} : Sig d x → Au d x.1
theorem DL.ent {d d' x} (h : DL R d d') (e : Ent d x) : ∃ y, Ent d' y ∧ DL R x y := by
  cases e with
  | send m => match h with | .cons _ (.cons (.n _) (.cons (.w _) (.cons (.cons (.set φ a b) _) _))) => exact ⟨_, .send (a _ m), b _ m⟩
  | block k m => match h with
    | .cons (.n _) (.cons _ (.cons (.set ψ g g') (.cons (.set ..) .nil))) =>
      have p := g _ k; have q := g' _ k; generalize ψ _ = z at p q; cases q with | set φ a b => exact ⟨_, .block p (a _ m), b _ m⟩
  | offer m => match h with | .cons (.w _) (.cons (.set φ a b) (.set ..)) => exact ⟨_, .offer (a _ m), b _ m⟩
theorem DL.sig {d d' x} (h : DL R d d') (e : Sig d x) : ∃ y, Sig d' y ∧ R x.1 y.1 ∧ R x.2 y.2 := by
  have two : ∀ {z}, DL R (.ws [x.1, x.2]) z → ∃ y : β × β, z = .ws [y.1, y.2] ∧ R x.1 y.1 ∧ R x.2 y.2 :=
    fun | .cons (.w a) (.cons (.w b) .nil) => ⟨(_, _), rfl, a, b⟩
  cases e with
  | pressX m => match h with | .cons (.cons ..) (.set φ a b) => exact let ⟨y, e, k⟩ := two (b _ m); ⟨y, .pressX (e ▸ a _ m), k⟩
  | plan m => match h with | .cons (.n _) (.cons _ (.cons (.set φ a b) .nil)) => exact let ⟨y, e, k⟩ := two (b _ m); ⟨y, .plan (e ▸ a _ m), k⟩
theorem DL.au {d d' x} (h : DL R d d') (e : Au d x) : ∃ y, Au d' y ∧ R x y := by
  cases e with
  | host => match h with | .cons (.w r) (.cons (.w _) (.cons (.w _) (.cons (.w _) .nil))) => exact ⟨_, .host, r⟩
  | plan => match h with
    | .cons (.n _) (.cons (.cons _ (.cons _ (.cons (.cons (.w r) _) _))) (.cons (.set ..) .nil)) => exact ⟨_, .plan, r⟩
  | sig s => exact let ⟨_, a, b⟩ := h.sig s; ⟨_, .sig a, b.1⟩

variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} {E : Env W} {w v : World (coreQ o P Hs low ar)} {d F S B}
theorem mem_sigs {ss : List (W × W)} {x : W × W} : Doc.ws [x.1, x.2] ∈ (Doc.list (ss.map fun x => Doc.ws [x.1, x.2])).toList ↔ x ∈ ss := by
  rw [toList_list, List.mem_map]
  exact ⟨fun ⟨_, m, e⟩ => by injection (Laws.ws _ _).1 e with a b; injection b with b; exact (Prod.ext a b :) ▸ m, fun m => ⟨_, m, rfl⟩⟩
theorem mem_ents {k : Pack W} {y} : dEnt y ∈ (Doc.list (k.map dEnt)).toList ↔ y ∈ k := by
  rw [toList_list, List.mem_map]; exact ⟨fun ⟨_, m, e⟩ => (Laws.ent _ _).1 e ▸ m, fun m => ⟨_, m, rfl⟩⟩
theorem three {γ} (l : List γ) : l = [] ∨ (∃ a, l = [a]) ∨ ∃ a b r, l = a :: b :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp
theorem apply_eq {st b st' fs ss} (h : (coreQ o P Hs low ar).apply st b = some (st', fs, ss)) :
    fs = List.flatMap (Pack.facts o P) b ∧ ss = [] := by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; exact ⟨rfl, rfl⟩
/-- an entry that shows no body, no signature, no account word -/
def Dull (d : Doc W) : Prop := (∀ x, ¬ Ent d x) ∧ ∀ a, ¬ Au d a
local macro "dull" : tactic => `(tactic| exact ⟨nofun, fun _ h => by cases h with | sig s => cases s⟩)
theorem dull_rl {l} {d : Doc W} (h : ∀ r, (r = .nil ∨ ∃ a b, r = .cons a b) → Dull (.cons r d)) : Dull (.cons (rl l) d) :=
  h _ (by cases l; exact .inl rfl; exact .inr ⟨_, _, rfl⟩)
theorem Emit.kind (e : Emit E w d F S B) : Dull d ∧ F = [] ∧ S = [] ∨
    (∀ a, ¬ Au d a) ∧ S = [] ∧ (∃ k : Pack W, (∀ y, Ent d (dEnt y) ↔ y ∈ k) ∧
      (F.map Prod.fst = k.facts o P ∨ ∃ x, some x ∈ w.packs ∧ k = x.pack.1 ∧ F = x.tab)) ∨
    (∀ x, ¬ Ent d x) ∧ F = [] ∧ (∀ x, Sig d x ↔ x ∈ S) ∧ ∀ a, Au d a → (∃ y ∈ E.accts, a = box.au o (E.seed y.1)) ∨
      ∃ x, some x ∈ w.plans ∧ x.plan.tmp ∈ d.words ∧ (a = x.plan.au ∨ ∃ s ∈ x.sigs, a = s.1) := by
  cases e with
  | nil | num | pressN | note | pk | pak | nseed => exact .inl ⟨by dull, rfl, rfl⟩
  | no | press => exact .inl ⟨dull_rl (by rintro _ (rfl | ⟨_, _, rfl⟩) <;> dull), rfl, rfl⟩
  | job0 | job => exact .inl ⟨(fun _ _ _ => dull_rl (by rintro _ (rfl | ⟨_, _, rfl⟩) <;> dull) : ∀ l (b s : Doc W), Dull (.cons (rl l) (.cons b (.set s)))) _ _ _, rfl, rfl⟩
  | ask l q =>
    refine .inl ⟨dull_rl ?_, rfl, rfl⟩
    show ∀ r, _ → Dull (.cons r (dl _ _))
    generalize List.mergeSort _ _ = s
    rintro _ (rfl | ⟨_, _, rfl⟩) <;> rcases three s with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> dull
  | @answer fs =>
    refine .inl ⟨?_, rfl, rfl⟩
    rcases three fs with rfl | ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩
    · dull
    · cases a <;> dull
    · cases a <;> cases b <;> dull
  | refused => exact .inl ⟨(by intros; dull : ∀ a b : Doc W, Dull (.list [a, b])) _ _, rfl, rfl⟩
  | seed =>
    refine .inr (.inl ⟨fun _ h => (by cases h with | sig s => cases s), rfl, [], fun y => ⟨fun h => ?_, nofun⟩, .inl rfl⟩)
    cases h
  | send l _ m =>
    exact .inr (.inl ⟨fun _ h => (by cases l <;> cases h with | sig s => cases s), rfl, _,
      fun y => ⟨fun h => by cases l <;> cases h with | send m => exact mem_ents.1 m, fun m => .send (mem_ents.2 m)⟩, .inr ⟨_, m, rfl, rfl⟩⟩)
  | offer _ _ e =>
    exact .inr (.inl ⟨fun _ h => (by cases h with | sig s => cases s), rfl, _,
      fun y => ⟨fun h => by cases h with | offer m => exact mem_ents.1 m, fun m => .offer (mem_ents.2 m)⟩, .inl e⟩)
  | @block _ rs b _ _ _ _ _ _ _ ap =>
    have na : ∀ t r b s (a : W), ¬ Au (.list [.n t, r, b, s]) a := fun _ _ _ _ _ h => by cases h with | sig s => cases s
    have fl : ∀ b : Blk W, b.flatMap (Pack.facts o P) = Pack.facts o P b.flatten := fun b => by
      induction b <;> simp_all [Pack.facts]
    have k : ∀ {b : Blk W} {s}, Doc.set s ∈ (dl dPack b).toList ↔ ∃ k ∈ b, .list (k.map dEnt) = s := by
      intro b s; rw [dl, toList_list, List.mem_map]; simp only [dPack, Doc.bag, Doc.set.injEq]
    refine .inr (.inl ⟨na _ _ _ _, (apply_eq ap).2, List.flatten b,
      fun y => ⟨fun h => ?_, fun m => ?_⟩, .inl ((apply_eq ap).1.trans (fl _))⟩)
    · cases rs <;> cases h with | block p m => obtain ⟨_, q, rfl⟩ := k.1 p; exact List.mem_flatten.2 ⟨_, q, mem_ents.1 m⟩
    · obtain ⟨_, p, m⟩ := List.mem_flatten.1 m; exact .block (k.2 ⟨_, p, rfl⟩) (mem_ents.2 m)
  | host m => exact .inr (.inr ⟨nofun, rfl, fun _ => ⟨nofun, nofun⟩, fun _ h => by
      cases h with | host => exact .inl ⟨_, m, rfl⟩ | sig s => cases s⟩)
  | pressX _ a e =>
    refine .inr (.inr ⟨nofun, rfl, fun _ => ⟨fun h => by cases h with | pressX m => exact mem_sigs.1 m, fun m => .pressX (mem_sigs.2 m)⟩, fun _ h => ?_⟩)
    cases h with | sig s => cases s with | pressX m =>
    obtain ⟨_, p, q⟩ := device_some e; obtain ⟨a, ma, rfl⟩ := a
    have := ((q _).1 (mem_sigs.1 m)).1
    cases (ite_some p).2; split at this
    · exact .inl ⟨a, ma, congrArg Prod.fst (List.mem_singleton.1 this)⟩
    · cases this
  | @plan _ x m =>
    have t : ∀ a b, x.plan.tmp ∈ (Doc.list [a, dPlan x.plan, b]).words := by simp [dPlan, Doc.list, Doc.words, Doc.ws]
    refine .inr (.inr ⟨nofun, rfl, fun _ => ⟨fun h => by cases h with | plan m => exact mem_sigs.1 m, fun m => .plan (mem_sigs.2 m)⟩,
      fun _ h => .inr ⟨x, m, t .., ?_⟩⟩)
    cases h with
    | plan => exact .inl rfl
    | sig s => cases s with | plan m => exact .inr ⟨_, mem_sigs.1 m, rfl⟩
end DevicePrivacy.LedgerRules.Criterion
