import Signer.JoinFacts
import Processor.JoinOpen
/-! From machine code to the program, and from the program to the specification. -/
namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical Spec Lang
open Problems (bytesOf)
variable {code : Entry → Proc} {O : Oracle} {F : Type}
attribute [local irreducible] Spec.keygen Spec.sign

def IsSeed (x : Bytes) : Prop := x.length = 32 ∧ IsBytes x
/-- No call has faulted, and keys and seeds have their form. -/
def Good (w : World) : Prop := w.fault = false ∧ (∀ k ∈ w.keys, KeyOk k) ∧ ∀ x ∈ w.seeds, IsSeed x
theorem good_start : Good {} := ⟨rfl, nofun, nofun⟩
theorem seed_bytes (ξ : Seed) : IsSeed (bytesOf ξ) :=
  ⟨Problems.PF.bytesOf_length ξ, fun b hb => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb; exact (ξ v).isLt⟩
theorem fit_sign {w : World} (h : Good w) {g x : Nat} {pk sk : Bytes} (e : w.keys[g]? = some (x :: pk, sk)) (q t : Bool) (msg : Octets) (rnd : Seed) :
    Fit (.sign q t) [[], msg.nat, sk, bytesOf rnd] :=
  have k := h.2.1 _ (List.mem_of_getElem? e) (List.cons_ne_nil _ _)
  ⟨_, _, _, rfl, IsBytes.nat msg, k.1, k.2, seed_bytes rnd⟩
theorem reply_noLeak (l : Events) : reply (noLeak l) = reply l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> first | rfl | exact ih
theorem any_noLeak (l : Events) : (noLeak l).any (·.isFault) = l.any (·.isFault) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> first | rfl | exact ih

/-- The events of a call that fits are calm, and keygen gives a key of the right form. -/
theorem fine_marks (C : Fine code) (O : Oracle) {e ins} (h : Fit e ins) :
    Calm (marks O (code e) ins) ∧ (e = .keygen → KeyOk (reply (marks O (code e) ins))) := by
  have g := C.refines O e ins h
  cases e with
  | keygen =>
    obtain ⟨ξ, rfl, -⟩ := h
    rw [show exec .keygen [[], [], [], ξ] = keygen ξ from rfl] at g
    generalize Lang.marks _ _ _ = l at g ⊢
    exact ⟨((keygen_fine ξ).gives g).1, fun _ => ((keygen_fine ξ).gives g).2⟩
  | sign q x =>
    obtain ⟨M, sk, rnd, rfl, -⟩ := h
    exact ⟨(sign_calm q x sk M rnd).gives (show Gives O (sign q x sk M rnd) _ from g), nofun⟩
theorem fine_noFault (C : Fine code) (O : Oracle) {e ins} (h : Fit e ins) : Ev.fault ∉ trace O (code e) ins := fun m => by
  have a := (fine_marks C O h).1.1
  rw [Lang.marks, any_noLeak, List.any_eq_false] at a
  exact a _ m rfl
theorem fine_opened (C : Fine code) : Fine fun e => Processor.opened (code e) where
  refines O e ins h := by
    have g := C.refines O e ins h
    cases e with
    | keygen => obtain ⟨ξ, rfl, -⟩ := h; rwa [Processor.marks_opened]
    | sign q x => obtain ⟨M, sk, rnd, rfl, -⟩ := h; rwa [Processor.marks_opened]
  checked e := Processor.checked_opened (C.checked e)
  cost e := by rw [Processor.cost_opened]; exact C.cost e
  four e := C.four e
/-- The world after a call with the coins x depends on the events without leakage only. -/
def after (w : World) (x : Bytes) : Cmd → Events → World
  | .sign g _ ext msg _, l => { w with log := (g, ext, msg.nat, (reply l).1) :: w.log, fault := w.fault || l.any (·.isFault) }
  | .make, l => { w with seeds := w.seeds ++ [x], keys := w.keys ++ [reply l], fault := w.fault || l.any (·.isFault) }
  | _, l => { w with fault := w.fault || l.any (·.isFault) }
theorem after_congr (w : World) (x : Bytes) (c : Cmd) {l l' : Events} (h : noLeak l = noLeak l') : after w x c l = after w x c l' := by
  have a : reply l = reply l' := by rw [← reply_noLeak, h, reply_noLeak]
  have b : l.any (·.isFault) = l'.any (·.isFault) := by rw [← any_noLeak, h, any_noLeak]
  cases c <;> simp only [after, a, b]
theorem fine_good (C : Fine code) (O : Oracle) {w : World} (hw : Good w) {c : Cmd} {ins} (h : Fit c.entry ins) {x : Bytes} (hx : IsSeed x) :
    Good (after w x c (Lang.marks O (code c.entry) ins)) := by
  have m := fine_marks C O h
  have f : (w.fault || (Lang.marks O (code c.entry) ins).any (·.isFault)) = false := by rw [hw.1, m.1.1]; rfl
  cases c with
  | make => exact ⟨f, fun k hk => (List.mem_append.1 hk).elim (hw.2.1 k) fun a => List.mem_singleton.1 a ▸ m.2 rfl,
      fun k hk => (List.mem_append.1 hk).elim (hw.2.2 k) fun a => List.mem_singleton.1 a ▸ hx⟩
  | _ => exact ⟨f, hw.2⟩

def msgOf : Cmd → Octets | .sign _ _ _ m _ => m | _ => []
def skLen : Cmd → Nat | .sign .. => 4896 | _ => 0
def isCall : Cmd → Prop | .xof _ | .expose _ => False | _ => True
/-- A step is a query, gives a key away, does nothing, or is a call on inputs that fit. The inputs do not depend on the way to run
the entries. -/
theorem step_cases {w : World} (hw : Good w) (c : Cmd) : (∃ p, c = .xof p) ∨ (∃ g, c = .expose g) ∨
    (isCall c ∧ ∀ run, step run w c = .ret (.seen [], w)) ∨
    ∃ (β : Type) (d : Dist β) (sk : Bytes) (r : β → Bytes), isCall c ∧ sk.length = skLen c ∧ IsBytes sk ∧ (∀ b, IsSeed (r b)) ∧
      (∀ b, Fit c.entry [[], (msgOf c).nat, sk, r b]) ∧
      ∀ (run : Exec) (O : Oracle) g, pv O g (step run w c) = d.E fun b =>
        pv O (fun l => g (.seen (l.map outside), after w (r b) c l)) (run c.entry [[], (msgOf c).nat, sk, r b]) := by
  cases c with
  | xof p => exact .inl ⟨p, rfl⟩
  | expose g => exact .inr (.inl ⟨g, rfl⟩)
  | make => exact .inr (.inr (.inr ⟨Seed, Problems.unifT Seed, [], bytesOf, trivial, rfl, IsBytes.nil, seed_bytes,
      fun ξ => ⟨_, rfl, seed_bytes ξ⟩, fun run O g => E_congr _ fun ξ => Quant.Sd.pv_map ..⟩))
  | again n =>
    rcases e : w.seeds[n]? with _ | ξ
    · exact .inr (.inr (.inl ⟨trivial, fun run => by simp only [step, e]⟩))
    · have k := hw.2.2 _ (List.mem_of_getElem? e)
      refine .inr (.inr (.inr ⟨Unit, .pure (), [], fun _ => ξ, trivial, rfl, IsBytes.nil, fun _ => k, fun _ => ⟨_, rfl, k⟩,
        fun run O g => ?_⟩))
      simp only [step, e, E_pure]
      exact Quant.Sd.pv_map ..
  | sign n q t msg rnd =>
    rcases e : w.keys[n]? with _ | ⟨_ | ⟨x, pk⟩, sk⟩
    · exact .inr (.inr (.inl ⟨trivial, fun run => by simp only [step, e]⟩))
    · exact .inr (.inr (.inl ⟨trivial, fun run => by simp only [step, e]⟩))
    · have k := hw.2.1 _ (List.mem_of_getElem? e) (List.cons_ne_nil _ _)
      refine .inr (.inr (.inr ⟨Unit, .pure (), sk, fun _ => bytesOf rnd, trivial, k.1, k.2, fun _ => seed_bytes _,
        fun _ => fit_sign hw e .., fun run O g => ?_⟩))
      simp only [step, e, E_pure]
      exact Quant.Sd.pv_map ..
theorem noLeak_twice (l : Events) : noLeak (noLeak l) = noLeak l := List.filter_filter.trans (by simp only [Bool.and_self]; rfl)

def erased (T : Sim) : Ans → Prog Cmd Ans (Ans × Unit)
  | .seen (x :: l) => (lift (T.feedP (x :: l))).map fun r => (.seen r.1, ())
  | a => .ret (a, ())
theorem addLeak_call (t : Unit) {c : Cmd} (hx : isCall c) :
    addLeak code t c = .ask c (erased (eraseEntry (code c.entry) [] (msgOf c).nat (skLen c) 32)) := by
  cases c with
  | xof p => cases hx
  | expose g => cases hx
  | _ => exact congrArg (Prog.ask _) (funext fun a => by rcases a with _ | _ | _ <;> rfl)
theorem to_spec (C : Fine code) (won : F → World → Orc Bool) (A : Prog Cmd Ans F) :
    Processor.wins (step (program code ())) {} won A ≤ Processor.wins (step exec) {} won ((A.via (addLeak code) ()).map (·.1)) := by
  rw [wins_eq, wins_eq, pvia_map, Orc.map_bind']
  refine V_le fun O => ?_
  rw [pv_bind, pv_bind]
  refine pv_via_le O (fun _ => 0) (fun w _ w' => w = w' ∧ Good w) (fun _ => False) nofun (fun w t w' c g g' _ hr _ hg => ?_)
    nofun (fun a w t w' h => by rw [h.1]) A (budget_zero A) ⟨rfl, good_start⟩
  obtain ⟨rfl, hw⟩ := hr
  rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, -, hr, hf, h⟩
  · exact hg _ _ _ _ ⟨rfl, hw⟩
  · exact hg _ _ _ _ ⟨rfl, hw⟩
  · rw [addLeak_call t hx, Prog.via, h, h]; exact hg _ _ _ _ ⟨rfl, hw⟩
  · rw [addLeak_call t hx, Prog.via, pv_bind, h, h]
    refine E_mono _ fun b => ?_
    have m := fine_marks C O (hf b)
    have gd := fine_good C O hw (hf b) (hr b)
    have fo := eraseEntry_follows (C.checked c.entry) O _ _ _ _ Lang.keeps_outside (fine_noFault C O (hf b))
    rw [Sim.Follows, marks_map Lang.keeps_outside (fine_noFault C O (hf b)), hl, (hr b).1] at fo
    rw [pv_gives O (C.refines O _ _ (hf b)), program, pv_gives O (events_gives ..), after_congr w _ c (noLeak_twice _).symm]
    unfold Lang.marks at m gd ⊢
    generalize noLeak _ = l' at m gd fo ⊢
    generalize trace _ _ _ = u at fo ⊢
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil m.1.2
    simp only [List.map_cons, erased] at fo ⊢
    rw [pvia_map, lift_via _ fun _ => rfl, Quant.Sd.pv_map, Quant.Sd.pv_map, pv_gives O (feedP_gives ..)]
    exact Rat.le_trans (hg _ _ () _ ⟨rfl, gd⟩) (le_of_eq' (congrArg (fun z => g' ((Ans.seen z, ()), _)) fo.symm))

variable {ι : Type} {B : ι → Processor.Binary Entry} {tr : ι → Processor.Trs Entry}
theorem unfit_ok {x : ι × Processor.Shell Entry} {c : Cmd} (hx : isCall c) (h : unfit B code x c = 0) :
    x.2.Ok (B x.1) code ∧ (msgOf c).nat.length ≤ 2 ^ 32 := by
  have k : ∀ l, Processor.unfit (B x.1) code x.2 l = 0 → x.2.Ok (B x.1) code ∧ ∀ m ∈ l, m.length ≤ 2 ^ 31 := fun l h => by
    unfold Processor.unfit at h
    split at h
    · next a => exact ⟨a.1, fun m hm => of_decide_eq_true (List.all_eq_true.1 a.2 m hm)⟩
    · cases h
  cases c with
  | xof p => cases hx
  | expose g => cases hx
  | make => exact ⟨(k _ h).1, Nat.zero_le _⟩
  | again => exact ⟨(k _ h).1, Nat.zero_le _⟩
  | sign n q t msg rnd =>
    have := (k _ h).2 msg List.mem_cons_self
    exact ⟨(k _ h).1, by rw [msgOf, Octets.nat, List.length_map]; omega⟩
theorem to_program (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) {X : Processor.Callee ι Entry}
    (hX : Processor.Plays B code X) (won : F → World → Orc Bool)
    (A : Prog (Cmd × ι × Processor.Shell Entry) Ans F) (hA : A.Budget (fun c => unfit B code c.2 c.1) 0) :
    Processor.wins (fun w c => step (X c.2) w c.1) {} won A ≤
      Processor.wins (step (program (fun e => Processor.opened (code e)) ())) {} won (Processor.through (toMachine tr) () A) := by
  rw [wins_eq, wins_eq, Processor.through, pvia_map, Orc.map_bind']
  refine V_le fun O => ?_
  rw [pv_bind, pv_bind]
  refine pv_via_le O _ (fun w _ w' => w = w' ∧ Good w) (fun _ => False) nofun (fun w t w' ⟨c, x⟩ g g' hc hr _ hg => ?_)
    nofun (fun a w t w' h => by rw [h.1]) A hA ⟨rfl, good_start⟩
  obtain ⟨rfl, hw⟩ := hr
  simp only [Prog.via, pv_bind]
  have tm : isCall c → ∀ y l, toMachine tr t (c, x) (.seen []) = (.seen [], ()) ∧ toMachine tr t (c, x) (.seen (y :: l)) =
      (.seen ((Processor.first (tr x.1) x.2 c.entry).feed (y :: l)).1, ()) := fun hx y l => by
    cases c with
    | xof p => cases hx
    | expose g => cases hx
    | _ => exact ⟨rfl, rfl⟩
  rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
  · exact hg _ _ _ _ ⟨rfl, hw⟩
  · exact hg _ _ _ _ ⟨rfl, hw⟩
  · rw [h, h]
    simp only [pv, (tm hx .fault []).1]
    exact hg _ _ _ _ ⟨rfl, hw⟩
  · rw [h, h]
    refine E_mono _ fun b => ?_
    have ok := unfit_ok hx hc
    have gd := fine_good (fine_opened C) O hw (hf b) (hr b)
    have nil : Processor.Small [] := ⟨Nat.zero_le _, IsBytes.nil⟩
    have sm : sk.length ≤ 2 ^ 32 := by
      have : skLen c ≤ 4896 := by cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
      omega
    obtain ⟨u, t, hu, e, tk⟩ := (hB x.1).call ok.1 O c.entry (a := []) (b := (msgOf c).nat) (c := sk) (d := r b)
      (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact nil
        · exact ⟨ok.2, IsBytes.nat _⟩
        · exact ⟨sm, hb⟩
        · exact ⟨by rw [(hr b).1]; decide, (hr b).2⟩)
      (fine_noFault (fine_opened C) O (hf b))
    have fm := Processor.feed_map outside (fun _ => rfl) (fun y hy l => by cases y <;> first | exact absurd rfl (hy _) | exact nofun)
      (Processor.first (tr x.1) x.2 c.entry) (.leak [] :: t)
    rw [tk.1, List.map_cons] at fm
    rw [Lang.marks, e, after_congr w _ c (noLeak_twice _)] at gd
    rw [pv_gives O (hX x _ _ O u hu), program, pv_gives O (events_gives ..), e, after_congr w _ c tk.2, List.map_cons]
    simp only [pv, (tm hx _ _).2, fm]
    exact hg _ _ () _ ⟨rfl, gd⟩
end MlDsa.Signer.Join
