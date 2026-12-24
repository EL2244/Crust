import Proof.Top.CheckSound
/-! # The checker for trees, with joins on the state at which a subtree first branches -/
namespace PQ.Top
open NistP.Edge Isa.Sym

variable {N L : Type} [DecidableEq N]

def walk (R : Rules N L) : Tree → St N → Names → Option (St N × List (Leaf N))
  | .leaf c vals, S, E => (all E.str vals).map fun v => (S, [⟨c, S, v⟩])
  | .call tag ins rest, S, E =>
    (all E.arg ins).bind fun a => (R.call tag a S).bind fun x => walk R rest x.1 (E.push x.2)
  | .bin o t a b rest, S, E =>
    (E.solid a).bind fun a => (E.solid b).bind fun b =>
      match a, b with
      | [.const u 8], [.const v 8] =>
        (o.eval t (u % 2 ^ 64) (v % 2 ^ 64)).bind fun r => walk R rest S (E.push [[.const r 8]])
      | a, b => let x := S.intern ⟨.bin o t a b, binWord S o t a b⟩; walk R rest x.2 (E.push [atom x.1 8])
  | .cast s t a rest, S, E =>
    (E.solid a).bind fun a => let x := S.intern ⟨.cast s t a, castWord S s t a⟩; walk R rest x.2 (E.push [atom x.1 8])
  | .test c yes no, S, E =>
    (E.solid c).bind fun c =>
      match (S.zero c).1.value S.known with
      | some true => walk R no S E
      | some false => walk R yes S E
      | none => (walk R yes { S with known := assume (S.zero c).1 false S.known } E).bind fun a =>
          (walk R no { S with known := assume (S.zero c).1 true S.known } E).map fun b => (S, a.2 ++ b.2)
  | .upTo ix bound rest, S, E => (E.solid [.seg ix]).bind fun x => if R.upTo S x bound then walk R rest S E else none
  | .sub t rest, S, E => (walk R t S E).bind fun y => (R.join y.1 y.2).bind fun x => walk R rest x.1 (E.push x.2)
  | .most code t rest, S, E => (walk R t S E).bind fun y => (R.join y.1 (y.2.filter (·.code == code))).bind fun x =>
      (walk R rest x.1 (E.push x.2)).map fun z => (y.1, z.2 ++ y.2.filter (·.code != code))
  | .loop code init body, S, E =>
    (all E.str init).bind fun v => (R.enter S v).bind fun x => (walk R body x.1 (E.push x.2.1)).bind fun y =>
      if y.2.all fun l => l.code != code || R.again x.2.2 l.st l.vals then some (S, y.2.filter (·.code != code)) else none
  | .stuck _, _, _ => none

variable {D : Sem N} {τ ρ : List Bytes}

def Past (D : Sem N) (τ : List Bytes) (y : St N × List (Leaf N)) (c : Nat) (v : List Bytes) : Prop :=
  ∃ ρ, Inv D (τ ++ ρ) y.1 ∧ Ends D (τ ++ ρ) y.2 c v

omit [DecidableEq N] in
theorem Past.later {y c v} (h : Past D (τ ++ ρ) y c v) : Past D τ y c v :=
  let ⟨ρ', a⟩ := h; ⟨ρ ++ ρ', by rwa [← List.append_assoc]⟩
omit [DecidableEq N] in
theorem Past.ends {y c v} (h : Past D τ y c v) : Ends D τ y.2 c v := let ⟨_, a⟩ := h; a.2.later
omit [DecidableEq N] in
theorem Past.here {S ls c v} (h : Inv D τ S) (e : Ends D τ ls c v) : Past D τ (S, ls) c v := ⟨[], by simpa using h, by simpa using e⟩

theorem walk_sound {R : Rules N L} {M} (ok : R.Ok D M) (T : Tree) :
    ∀ {S E y τ σ}, walk R T S E = some y → Inv D τ S → Named τ σ E → Good M T σ (Past D τ y) := by
  induction T with
  | leaf c vals =>
    intro S E ls τ σ e h r
    obtain ⟨v, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .here h ⟨_, List.mem_singleton.2 rfl, [], rfl, by simpa using h, by simpa using r.strs' e0⟩
  | call tag ins rest ih =>
    intro S E ls τ σ e h r i hi
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p, k⟩ := ok.call e2 h (r.args e1 hi)
    refine ⟨p, fun o a b => ?_⟩
    obtain ⟨ρ, h', m⟩ := k o a b
    exact (ih e h' ((r.mono ρ).push m)).mono fun _ _ => Past.later
  | bin o t a b rest ih =>
    intro S E ls τ σ e h r w hw lt
    obtain ⟨a', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b', e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ba, ea⟩ := r.solid e1
    obtain ⟨bb, eb⟩ := r.solid e2
    rw [ea, eb] at hw
    split at e
    · obtain ⟨w', e3, e⟩ := Option.bind_eq_some_iff.1 e
      rw [nat_const, nat_const, show 256 ^ 8 = 2 ^ 64 from rfl, e3] at hw
      cases hw
      exact ih e h (r.push (l := [_]) (v := [_]) ⟨Mt.const _ 8, trivial⟩)
    · obtain ⟨ρ, h', m⟩ := h.internMt (e := ⟨.bin o t a' b', binWord S o t a' b'⟩) (x := word w) (k := 8)
        ⟨by simp [Node.below, ba, bb], ⟨w, hw, rfl⟩, fun z hz => ⟨by simp [word], by rw [little_of_word lt]; exact h.binWord ba bb hw hz⟩⟩
        (fun y ⟨w', a, b⟩ => by rw [hw] at a; cases a; exact b) (by simp [word])
      exact (ih e h' ((r.mono ρ).push (l := [_]) (v := [_]) ⟨m, trivial⟩)).mono fun _ _ => Past.later
  | cast s t a rest ih =>
    intro S E ls τ σ e h r
    obtain ⟨a', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ba, ea⟩ := r.solid e1
    obtain ⟨ρ, h', m⟩ := h.internMt (e := ⟨.cast s t a', castWord S s t a'⟩) (k := 8)
      ⟨ba, rfl, fun z hz => ⟨by simp [word], h.castWord ba hz⟩⟩ (fun y a => a) (by simp [word])
    rw [Good, ea]
    exact (ih e h' ((r.mono ρ).push (l := [_]) (v := [_]) ⟨m, trivial⟩)).mono fun _ _ => Past.later
  | test c yes no i1 i2 =>
    intro S E ls τ σ e h r
    obtain ⟨c', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bc, ec⟩ := r.solid e1
    have z := h.zero bc
    rw [Good, ec]
    split at e
    · rw [ite_eq_left (z.2.1.2 ((h.known.value ‹_›).2 rfl))]; exact i2 e h r
    · rw [ite_eq_right fun c => Bool.noConfusion ((h.known.value ‹_›).1 (z.2.1.1 c))]; exact i1 e h r
    · obtain ⟨a, e2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨b, e3, rfl⟩ := Option.map_eq_some_iff.1 e
      split
      · exact (i2 e3 ⟨h.n, h.tab, h.known.assume z.1 (by simpa using z.2.1.1 ‹_›)⟩ r).mono fun _ _ k =>
          .here h (k.ends.sub fun _ => List.mem_append_right _)
      · exact (i1 e2 ⟨h.n, h.tab, h.known.assume z.1 (by simpa using mt z.2.1.2 ‹_›)⟩ r).mono fun _ _ k =>
          .here h (k.ends.sub fun _ => List.mem_append_left _)
  | upTo ix bound rest ih =>
    intro S E ls τ σ e h r
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bx, ex⟩ := r.solid e1
    split at e
    · exact ⟨by rw [Seg.nat, ex]; exact ok.upTo ‹_› h bx, ih e h r⟩
    · cases e
  | sub t rest i1 i2 =>
    intro S E ls τ σ e h r
    obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    refine (i1 e1 h r).mono fun c v ⟨ρ0, h0, k⟩ => ?_
    obtain ⟨ρ, h', m⟩ := ok.join e2 h0 k
    exact (i2 e h' (((r.mono ρ0).mono ρ).push m)).mono fun _ _ a => a.later.later
  | most code t rest i1 i2 =>
    intro S E ls τ σ e h r
    obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e3, rfl⟩ := Option.map_eq_some_iff.1 e
    refine (i1 e1 h r).mono fun c v ⟨ρ0, h0, f, hf, ρ1, ec, k⟩ => ?_
    split
    · obtain ⟨ρ, h', m⟩ := ok.join e2 h0 ⟨f, List.mem_filter.2 ⟨hf, by simp [*]⟩, ρ1, ec, k⟩
      exact (i2 e3 h' (((r.mono ρ0).mono ρ).push m)).mono fun _ _ a =>
        ⟨ρ0, h0, a.ends.later.sub fun _ => List.mem_append_left _⟩
    · exact ⟨ρ0, h0, f, List.mem_append_right _ (List.mem_filter.2 ⟨hf, by simpa [ec]⟩), ρ1, ec, k⟩
  | loop code init body i1 =>
    intro S E ls τ σ e h r
    obtain ⟨v, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, e3, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨I, k, h0, step⟩ := ok.loop e2 h (r.strs' e1)
    refine ⟨I, k, h0, fun φ k hk => ?_⟩
    obtain ⟨ρ, h', m, next⟩ := step φ k hk
    refine (i1 e3 h' ((r.mono ρ).push m)).mono fun c w p => ?_
    obtain ⟨f, hf, ρ', ec, hi, hm⟩ := p.ends
    split at e <;> cases e
    have := List.all_eq_true.1 ‹_› f hf
    split
    · exact next _ _ _ _ (by simpa [*] using this) hi hm
    · exact .here h (Ends.later ⟨f, List.mem_filter.2 ⟨hf, by simpa [ec]⟩, ρ', ec, hi, hm⟩)
  | stuck => intro _ _ _ _ _ e; cases e

end PQ.Top
