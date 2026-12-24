-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.ProgMaking`.
import MoulinHelped.Adaptive.Counted.Proof.Code.ProgMake
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinHelped.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Function
open Cost.Data (code)
variable {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

abbrev Making := Row × (ℕ → Fp) × (ℕ → Fp)
abbrev keying : _root_.Cost.Rep Making := _root_.Cost.both row (_root_.Cost.both (table fp) (table fp))
abbrev Gated := ((ℕ → Fp) × (ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)
abbrev gated : _root_.Cost.Rep Gated := _root_.Cost.both (_root_.Cost.both (capped 4352 fp) (_root_.Cost.both (capped 128 fp) fp)) (capped 6 (_root_.Cost.both (capped 22 fp) fp))
def tying (x : Making) (s : ℕ → Fp) : Program Fp ((ℕ → Fp) × (ℕ → Fp) × Fp) :=
  (maskedOpen true 4352 [] fun i => if i < 2816 then s i else ∑ j ∈ range 20, (2 : Fp) ^ j • keyBits x.2.2 (20 * (i - 2816) + j)).par
    (gram x.1 s)
def opening (x : Making) : Program Fp Gated :=
  (trits 5632 (after 33 x.2.1) >>= fun t => tying x fun i => (3 : Fp) • t (2 * i) + t (2 * i + 1)).par (gates x.2.2)
theorem opening_made : Made (2 ^ 18 + 2 ^ 17 + 2 ^ 15) fun c => ∀ E (z : Held keying),
    Lifted E z.w (opening z.a) gated c (25 * 2 ^ 30) 17000 :=
  ⟨_, fun E z => Lifted.le (Lifted.par (Lifted.bind (Lifted.call (x := z.a.2.1) (s := table fp) Ev.want fun w e => trits_made.spec E ⟨_, w, e⟩)
      fun t => Lifted.keep (s := capped 2816 fp) (f := tying z.a) (ev_capped (ev_fixed 2816) (fun i _ => gets) fun i l => by
          rw [t.ok.2 _ (by omega), t.ok.2 _ (by omega), smul_zero, add_zero])
        fun s => Lifted.par (Lifted.masked (M := 4352) (by omega) (ev_fixed _) fun i _ => by simp only [List.map_nil, keyBits]; exact gets)
          (Lifted.call (x := (z.a.1, s.a)) (s := _root_.Cost.both row (lower 3100 fp)) gets fun w e => gram_made.spec E ⟨_, w, e⟩))
      (Lifted.call (x := z.a.2.2) (s := table fp) Ev.want fun w e => gates_made.spec E ⟨_, w, e⟩))
      (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def keyOuts (x : Making) (a : Gated) (bits : ℕ → Fp) : Outputs Fp :=
  ⟨fun _ => none, byName (update (update (update (update (update (update (update 0 0 fun i => if i < 2816 then a.1.1 i else a.1.2.1 (i - 2816))
    4 (after 2816 a.1.1)) 5 bits) 2 (below 21 x.2.1)) 3 (below 12 (after 21 x.2.1))) 6 (below 2968 (after 10147 x.2.1)))
    7 (below 56 (after 13115 x.2.1))) 0⟩
theorem keyOuts_made : Made 4000 fun c => ∀ E (z : Held (_root_.Cost.both keying (_root_.Cost.both gated (capped 2 fp)))),
    Ev E z.w (keyOuts z.a.1 z.a.2.1 z.a.2.2) outs c (2 ^ 22) :=
  ⟨_, fun E z => by
    have h1 : Ev E z.w (fun i => if i < 2816 then z.a.2.1.1.1 i else z.a.2.1.1.2.1 (i - 2816)) (capped 8192 fp) _ _ :=
      Ev.into' (ev_capped (r := fp) (ev_fixed 3000) (fun i _ => gets) fun i l => by
        rw [if_neg (by omega)]; exact z.ok.2.1.1.2.1.2 _ (by omega))
    have h2 : Ev E z.w (after 2816 z.a.2.1.1.1) (capped 8192 fp) _ _ := Ev.into' (ev_capped (r := fp) (ev_fixed 1536)
      (fun i _ => by unfold after; exact Ev.want) fun i l => z.ok.2.1.1.1.2 _ (by omega))
    have h3 : Ev E z.w z.a.2.2 (capped 8192 fp) _ _ := gets
    have h4 : Ev E z.w (below 21 z.a.1.2.1) (capped 8192 fp) _ _ := Ev.into' (ev_capped (r := fp) (ev_fixed 21)
      (fun i l => by simp only [below, if_pos l]; exact Ev.want) fun i l => if_neg (not_lt.2 l))
    have h5 : Ev E z.w (below 12 (after 21 z.a.1.2.1)) (capped 8192 fp) _ _ := Ev.into' (ev_capped (r := fp) (ev_fixed 12)
      (fun i l => by simp only [below, if_pos l]; unfold after; exact Ev.want) fun i l => if_neg (not_lt.2 l))
    have h9 : Ev E z.w (below 2968 (after 10147 z.a.1.2.1)) (capped 8192 fp) _ _ := Ev.into' (ev_capped (r := fp) (ev_fixed 2968)
      (fun i l => by simp only [below, if_pos l]; unfold after; exact Ev.want) fun i l => if_neg (not_lt.2 l))
    have h10 : Ev E z.w (below 56 (after 13115 z.a.1.2.1)) (capped 8192 fp) _ _ := Ev.into' (ev_capped (r := fp) (ev_fixed 56)
      (fun i l => by simp only [below, if_pos l]; unfold after; exact Ev.want) fun i l => if_neg (not_lt.2 l))
    have h6 : Ev E z.w (0 : ℕ → ℕ → Fp) (table (capped 8192 fp)) _ _ := Ev.blank
    have h7 : Ev E z.w (0 : ℕ → ℕ → ℕ → Fp) (table (table (capped 8192 fp))) _ _ := Ev.blank
    have h8 : Ev E z.w (keyOuts z.a.1 z.a.2.1 z.a.2.2).shared (table (capped 8192 fp)) _ _ := ev_byName Ev.want h7
    exact Ev.le (h8.tag 0 fun _ u => ⟨fun _ => get_zero _, fun x => (u x).1, fun x k l => (u x).2 k (by omega), fun _ _ g => (by cases g),
      fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def closing (x : Making) (a : Gated) (found : List ℕ) : Program Fp (Outputs Fp) :=
  need (2 ≤ found.length) >>= fun _ => keyTest x.1
    (fun i => ⟨22, after (30720 + 44 * found.getD i 0) (keyBits x.2.2), (a.2 (found.getD i 0)).1⟩)
    (fun i => if i = 0 then ((x.1.sc1 : Fp) ^ 2)⁻¹ • a.1.2.1 0 else a.1.2.2) >>= fun bits => pure (keyOuts x a bits)
attribute [local irreducible] trits in
theorem making_eq' (x : Making) : keygenProgram x.1 x.2.1 x.2.2 = opening x >>= fun a =>
    closing x a ((List.range 6).filter fun c => (a.2 c).2 = 1) := by
  refine congrArg₂ bind rfl (funext fun a => congrArg₂ bind rfl (funext fun _ => congrArg₂ bind rfl (funext fun b => congrArg pure ?_)))
  refine congrArg₂ Outputs.mk rfl (funext fun y => ?_)
  cases y <;> rfl
theorem making_fl : Made (2 ^ 19 + 2 ^ 16) fun c => ∀ E (z : Held keying),
    Lifted E z.w (keygenProgram z.a.1 z.a.2.1 z.a.2.2) outs c (27 * 2 ^ 30) (2 ^ 15) :=
  ⟨_, fun E z => by
    rw [making_eq']
    exact Lifted.le (Lifted.bind (opening_made.spec E z) fun a => Lifted.keep (s := many (sized 5) 6) (f := closing z.a a.a) gets fun l =>
      Lifted.bind (f := fun _ => _) (Lifted.need Ev.wantCode) fun g => Lifted.bind (Lifted.call (s := _root_.Cost.both row (_root_.Cost.both (lower 3 number) (lower 3 fp)))
        (x := (z.a.1, fun i => ⟨22, after (30720 + 44 * l.a.getD i 0) (keyBits z.a.2.2), (a.a.2 (l.a.getD i 0)).1⟩,
          fun i => if i = 0 then ((z.a.1.sc1 : Fp) ^ 2)⁻¹ • a.a.1.2.1 0 else a.a.1.2.2)) (by
          have h1 : Ev E (pair (pair (pair z.w a.w) l.w) g.w) (fun i => (⟨22, after (30720 + 44 * l.a.getD i 0) (keyBits z.a.2.2),
              (a.a.2 (l.a.getD i 0)).1⟩ : Num Fp)) (lower 3 number) _ _ := ev_lower (ev_fixed 3) fun i _ =>
            ev_number (Ev.upto (ev_num 22 6) (by omega)) (fun j => by simp only [after, keyBits]; exact Ev.want) fun j => Ev.want
          have h2 : Ev E (pair (pair (pair z.w a.w) l.w) g.w) (fun i => if i = 0 then ((z.a.1.sc1 : Fp) ^ 2)⁻¹ • a.a.1.2.1 0 else a.a.1.2.2)
            (lower 3 fp) _ _ := ev_lower (ev_fixed 3) fun i _ => gets
          exact Ev.want) fun w e => keyTest_made.spec E ⟨(z.a.1, fun i => ⟨22, after (30720 + 44 * l.a.getD i 0) (keyBits z.a.2.2), (a.a.2 (l.a.getD i 0)).1⟩,
          fun i => if i = 0 then ((z.a.1.sc1 : Fp) ^ 2)⁻¹ • a.a.1.2.1 0 else a.a.1.2.2), w, e⟩)
        fun b => Lifted.done (Ev.comp (e := (z.a, a.a, b.a)) (r := _root_.Cost.both keying (_root_.Cost.both gated (capped 2 fp))) Ev.want
          fun w e => keyOuts_made.spec E ⟨_, w, e⟩)) (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Replay
