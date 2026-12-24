import Frm.TestBox
import Frm.LssDefs
/-! Tests of linear sharings, ideal tags, the dealing and the MPC layer with tags, on a line over the integers. -/
namespace Frm.Test.Lay
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss

/-- Committee 0 shares x on the line x + ρ t, and row k is its value at t = 4 − k. Party 3 holds rows 0 and 1, party 4 row 2 and party 9
row 3. Committee 1 (parties from 10 on) shares on 2 x + ρ₀ k + ρ₁. The second column of committee 0 lies outside its dimension. -/
def line : Par Nat (Fin 4) Int where
  com i := i / 10
  rows i := if i % 10 = 3 then [0, 1] else if i % 10 = 4 then [2] else if i % 10 = 9 then [3] else []
  one c _ := c + 1
  mat c k j := if c = 0 then (if j = 0 then 4 - k else 1) else if j = 0 then k else 1
  dim c := c + 1
  κ c j := if c = 0 then -1 else j + 5
def row4 (a b c d : Int) : Fin 4 → Int | 0 => a | 1 => b | 2 => c | 3 => d
private theorem ext4 {f g : Fin 4 → Int} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 :=
  ⟨fun h => by simp [h], fun ⟨a, b, c, d⟩ => funext fun | 0 => a | 1 => b | 2 => c | 3 => d⟩

/-- A tag is valid for the sender and payload that were sent, or for a corrupt sender. The adversary reads all payloads. -/
theorem tags_run : Says (tags (· == 9) Nat)
    [hon (.check 3 5) false, hon (.check 9 5) true, hon (.send 3 5) true, hon (.check 3 5) true, hon (.check 3 6) false, hon (.check 4 5) false,
     hon (.send 4 6) true, hon (.check 3 5) true, adv () [(4, 6), (3, 5)], adv () [(4, 6), (3, 5)]] := by
  steps [tags]

/-- The checks of a list stop at the first invalid tag, and a lookup finds the first entry. -/
theorem checks :
    let st : Step Nat (TgH Nat Nat) Bool := fun n q => .pure (match q with | .check j x => j < x | _ => false, n + 1)
    (((checkEach (fun _ => 5) [3, 4]).run st 0).atoms, ((checkEach (fun _ => 5) [3, 6, 4]).run st 0).atoms, ((checkEach id []).run st 0).atoms) =
      ([((true, 2), 1)], [((false, 2), 1)], [((true, 0), 1)]) ∧
    lookup [(1, 5), (2, 6), (2, 7)] 2 = some 6 ∧ lookup [(1, 5)] 2 = none := by
  refine ⟨by decide +kernel, ?_⟩
  simp [lookup]

/-- The sharing of 1, the rows of a sharing, and the shares and opening shares of a party, which are 0 outside its rows. -/
theorem rows :
    ([0, 1, 2, 3].map (line.ell 0), [0, 1, 2, 3].map (line.ell 1)) = ([-3, -2, -1, 0], [8, 13, 18, 23]) ∧
    ([0, 1, 2, 3].map (line.row 0 (7 : Int) fun j => 10 + j), [0, 1, 2, 3].map (line.row 1 (7 : Int) fun j => 10 + j)) = ([47, 37, 27, 17], [25, 35, 45, 55]) ∧
    line.share (fun j => (10 + j : Int)) 7 3 = row4 19 16 0 0 ∧ line.share (fun j => (10 + j : Int)) 7 9 = row4 0 0 0 10 ∧
    line.share (fun j => (10 + j : Int)) 7 14 = row4 0 0 157 0 ∧
    line.ent 3 (⟨0, [], [], fun v => v 1 + 100 * v 2⟩ : Req Nat Nat Int Int) (fun g k => g + k) = row4 201 302 0 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp +decide [ext4, Par.share, Par.ent, line, row4]

/-- Privacy holds if the sharing of 1 vanishes on every row of every corrupt party. -/
theorem hides : line.Hides (· == 9) ∧ line.Hides (fun _ => false) ∧ line.Hides (· == 5) ∧ ¬ line.Hides (· == 4) ∧ ¬ line.Hides (· == 19) ∧
    ¬ line.Hides (fun i => i == 9 || i == 4) ∧ ¬ { line with rows := fun _ => [3, 2] }.Hides (· == 9) := by
  simp +decide [Par.Hides, line]

/-- A combination recovers the secret if it has weight 1 on the secret and 0 on each coin inside the dimension. -/
theorem recovers :
    let a (x y : Int) (b : Nat × Fin 4) := if b.2 = 1 then x else y
    line.Recovers 0 [(3, 1), (4, 2)] (a (-2) 3) ∧ ¬ line.Recovers 0 [(3, 1), (4, 2)] (a (-4) 6) ∧ ¬ line.Recovers 0 [(3, 1), (4, 2)] (a 0 1) ∧
      ¬ { line with dim := fun _ => 2 }.Recovers 0 [(3, 1), (4, 2)] (a (-2) 3) ∧ ¬ line.Recovers 1 [(3, 1), (4, 2)] (a (-2) 3) := by
  simp +decide [Par.Recovers, line, Nat.forall_lt_succ_right]

/-- A set is a quorum if it lies in one committee and rows of its honest members recover the secret. -/
theorem quorum : line.Quorum (· == 9) (· = [3, 4, 9]) ∧ line.Quorum (· == 9) (fun _ => False) ∧
    ¬ line.Quorum (· == 9) (fun W => W = [3, 4, 9] ∨ W = [4, 9]) ∧ ¬ line.Quorum (· == 9) (· = [3, 4, 14]) ∧
    ¬ line.Quorum (· == 9) (· = [4]) ∧ ¬ line.Quorum (· == 9) (· = [13, 14]) := by
  have one : ∀ W : List Nat, (∀ j ∈ W, j = 4 ∨ j = 9) → 4 ∈ W → ¬ ∃ c, (∀ j ∈ W, line.com j = c) ∧ ∃ B a,
      (∀ b ∈ B, b.1 ∈ W ∧ (b.1 == 9) = false ∧ b.2 ∈ line.rows b.1) ∧ line.Recovers c B a := fun W hW h4 ⟨c, hc, B, a, hB, h, h'⟩ => by
    cases hc 4 h4
    have e : ksum B (fun b => a b * line.mat 0 b.2 0) = 2 * ksum B (fun b => a b * line.one 0 b.2) := by
      clear h h'
      induction B with
      | nil => rfl
      | cons b B ih =>
        obtain ⟨m, n, k⟩ := hB b (by simp)
        have : b.2 = 2 := by rcases hW _ m with e | e <;> simp_all [line]
        have ih := ih fun b h => hB b (by simp [h])
        simp only [ksum, List.foldr_cons, this] at ih ⊢
        rw [ih]; simp [line]; omega
    exact absurd (e.symm.trans (h' 0 (by decide))) (by rw [show ksum B (fun b => a b * line.one 0 b.2) = 1 from h]; decide)
  refine ⟨?_, fun _ => False.elim, fun h => one _ (by simp) (by simp) (h _ (.inr rfl)), fun h => ?_, fun h => one _ (by simp) (by simp) (h _ rfl), fun h => ?_⟩
  · rintro _ rfl; exact ⟨0, by decide, [(3, 1), (4, 2)], _, by decide, recovers.1⟩
  · obtain ⟨c, h, _⟩ := h _ rfl; exact absurd ((h 3 (by simp)).trans (h 14 (by simp)).symm) (by decide)
  · obtain ⟨c, hc, B, a, -, h, -⟩ := h _ rfl
    cases hc 13 (by simp)
    have : 2 ∣ ksum B fun b => a b * line.one 1 b.2 := by
      clear h; induction B with
      | nil => simp [ksum]
      | cons b B ih => exact Int.dvd_add (Int.dvd_mul_left ..) ih
    exact absurd (h ▸ this) (by decide)

/-- Every admissible map has to be linear in the records named. -/
theorem linear :
    let B (φ : (Nat → Int) → Int) : BoxPar Nat Int Int := ⟨fun _ => false, fun _ => True, fun G ψ => G = [1, 2] ∧ (ψ = φ ∨ ψ = (· 1)), 0⟩
    Linear Int (B fun v => v 1 + 2 * v 2) ∧ ¬ Linear Int (B fun v => v 1 + 1) := by
  refine ⟨?_, fun h => absurd ((h _ _ ⟨rfl, .inl rfl⟩).lin (fun _ => 0) (fun _ => 0) 1) (by decide)⟩
  rintro _ _ ⟨rfl, rfl | rfl⟩
  · exact lin_sides.1
  · exact ⟨fun _ _ _ => rfl, fun _ _ h => h 1 (by simp)⟩

/-- The rows of 3, 4 and 9 form a word of the code if they lie on a line through v. -/
theorem code (e : Nat → Fin 4 → Int) (v : Int) : line.Code 0 [3, 4, 9] e v ↔
    e 3 0 - e 3 1 = e 4 2 - e 9 3 ∧ e 3 1 - e 4 2 = e 4 2 - e 9 3 ∧ v = 2 * e 9 3 - e 4 2 := by
  simp +decide [Par.Code, Par.row, line, msum, Mod.smul, List.range_succ]
  exact ⟨fun ⟨ρ, h⟩ => by omega, fun h => ⟨fun _ => e 4 2 - e 9 3, by dsimp only; omega⟩⟩
/-- The value of a list is the secret of its sharing, and 0 if it has none. -/
theorem value (e : Nat → Fin 4 → Int) : line.value 0 [3, 4, 9] e =
    if e 3 0 - e 3 1 = e 4 2 - e 9 3 ∧ e 3 1 - e 4 2 = e 4 2 - e 9 3 then 2 * e 9 3 - e 4 2 else 0 := by
  unfold Par.value
  split <;> rename_i h
  · have := (code ..).1 (Classical.choose_spec h); rw [if_pos ⟨this.1, this.2.1⟩]; exact this.2.2
  · exact (if_neg fun k => h ⟨_, (code ..).2 ⟨k.1, k.2, rfl⟩⟩).symm

/-- As steps, for answers that hold rows. -/
local macro "walks" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [Says, Res.sys, Proto.on, Simu.on, Res.par, $ds,*]
  refine ⟨_, fun G => by unfolds [$ds,*]; rfl, ?_⟩
  repeat first
    | exact True.intro
    | refine ⟨_, fun G => by unfolds [ext4, $ds,*]; refine congrArg G (Prod.ext ?_ rfl); simp +decide [ext4, put, $ds,*], ?_⟩
    | refine And.intro (fun G => by unfolds [$ds,*]) ?_))

/-- Party i holds the records below its last digit. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 % 10 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩

/-- The visible part is set once for a record and a committee, before a share leaves, and is 0 otherwise. Only corrupt shares are shown, and
before the first read they are those of the default value. -/
theorem deal_run : Says ((deal line (fun i => i == 9 || i == 14) 77).on src)
    [adv (.inl (.set 1 0 fun _ => 5)) (.inl none), stops (.inl (.set 1 0 fun _ => 6)), adv (.inl (.set 2 1 fun j => j + 1)) (.inl none),
     hon (3, 5) none, adv (.inl (.set 5 0 fun _ => 1)) (.inl none), hon (3, 1) (some (2, row4 (-13) (-7) 0 0)), hon (4, 1) (some (2, row4 0 0 (-1) 0)),
     adv (.inl (.peek 1 9)) (.inl (some (row4 0 0 0 5))), adv (.inl (.peek 1 4)) (.inl none), adv (.inl (.peek 2 14)) (.inl (some (row4 0 0 1390 0))),
     hon (13, 2) (some (5, row4 186 302 0 0)), adv (.inl (.peek 2 14)) (.inl (some (row4 0 0 418 0))),
     hon (4, 2) (some (5, row4 0 0 (-23) 0)), stops (.inl (.set 2 0 fun _ => 6)), adv (.inl (.set 0 0 fun _ => 6)) (.inl none),
     adv (.inl (.peek 3 4)) (.inl none), adv (.inl (.set 3 0 fun _ => 6)) (.inl none),
     adv (.inl (.peek 3 14)) (.inl (some (row4 0 0 1386 0))), stops (.inl (.set 3 1 fun _ => 6)), adv (.inr ()) (.inr 5)] := by
  walks [deal, src, read1, Cache.keep, Cache.val, Vis.at, Vis.fix, Par.share, line]

/-- Sets have three or more members, and requests name at most two records. -/
def bpar : BoxPar Nat Int Int := ⟨(· == 9), (3 ≤ ·.length), fun G _ => G.length ≤ 2, 77⟩
def rq (l : Nat) (W G : List Nat) : Req Nat Nat Int Int := ⟨l, W, G, fun v => v 1 + 100 * v 2⟩
/-- A delivered list with the rows a and b of party 3, c of party 4 and d of party 9. -/
def lst (a b c d : Int) (i : Nat) : Fin 4 → Int := if i = 3 then row4 a b 0 0 else if i = 4 then row4 0 0 c 0 else row4 0 0 0 d
private theorem has_code (e : Nat → Fin 4 → Int) : (∃ v, line.Code 0 [3, 4, 9] e v) ↔ e 3 0 - e 3 1 = e 4 2 - e 9 3 ∧ e 3 1 - e 4 2 = e 4 2 - e 9 3 := by
  simp [code]
private theorem com : line.com 3 = 0 ∧ line.com 4 = 0 ∧ line.com 9 = 0 := by decide

/-- The layer refuses the requests that the resource for openings refuses, and sends nothing for them. -/
theorem engine_refuses : Says (engine line bpar ((deal line bpar.cor 77).on src))
    [hon (.info 3 5) (.pub none), hon (.info 3 1) (.pub (some 2)), hon (.info 3 1) (.pub (some 2)),
     hon (.opn 9 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 5 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 3 (rq 0 [3, 4] [1])) (.bit false),
     hon (.opn 3 (rq 0 [3, 4, 9] [0, 1, 2])) (.bit false), hon (.opn 3 (rq 0 [3, 4, 9] [1, 3])) (.bit false), adv (.inr (.inr ())) (.inr (.inr [])),
     adv (.inr (.inl (.inr ()))) (.inr (.inl (.inr 5)))] := by
  walks [engine, parties, onCall, who, tags, deal, src, bpar, rq, readAll, read1, Cache.keep]

/-- The calls of an opening of x₁ + 100 x₂ = 2110 with visible coin 5, and the answers. A list is accepted only from an honest receiver, with its
own opening share, on a line, and with the tags of all honest senders. -/
def opening : List ((BH Nat Nat Int Int ⊕ EA Nat (Fin 4) Nat Int Int (DN Nat Int ⊕ Unit)) ×
    Option (BB Nat Int ⊕ EC Nat (Fin 4) Nat Int Int (Option (Fin 4 → Int) ⊕ Nat))) :=
  let r := rq 0 [3, 4, 9] [1, 2]
  let e := lst (-6310) (-4205) (-2100) 5
  [adv (.inr (.inl (.inl (.set 1 0 fun _ => 5)))) (.inr (.inl (.inl none))), stops (.inr (.inl (.inl (.set 1 0 fun _ => 5)))),
   adv (.inl (3, r, e)) (.inl false), hon (.opn 3 r) (.bit true), adv (.inr (.inr ())) (.inr (.inr [(3, r, e 3)])),
   adv (.inl (3, r, e)) (.inl false), adv (.inl (4, r, e)) (.inl false), hon (.opn 4 r) (.bit true),
   adv (.inr (.inr ())) (.inr (.inr [(4, r, e 4), (3, r, e 3)])), adv (.inl (9, r, e)) (.inl false),
   adv (.inl (3, r, lst (-6310) (-4205) (-2100) 6)) (.inl false), adv (.inl (3, r, lst (-6309) (-4204) (-2099) 6)) (.inl false),
   adv (.inl (4, r, lst (-6308) (-4204) (-2100) 4)) (.inl false), adv (.inl (4, r, lst (-6310) (-4205) (-2099) 5)) (.inl false),
   hon (.get 3 r) (.val none), adv (.inl (3, r, e)) (.inl true), hon (.get 3 r) (.val (some 2110)), hon (.get 4 r) (.val none),
   hon (.get 3 (rq 1 [3, 4, 9] [1])) (.val none), adv (.inl (4, r, e)) (.inl true), hon (.get 4 r) (.val (some 2110)),
   adv (.inr (.inl (.inl (.peek 1 9)))) (.inr (.inl (.inl (some (row4 0 0 0 5))))), adv (.inr (.inl (.inl (.peek 1 4)))) (.inr (.inl (.inl none))),
   adv (.inr (.inl (.inl (.peek 3 9)))) (.inr (.inl (.inl (some (row4 0 0 0 0))))), stops (.inr (.inl (.inl (.set 3 0 fun _ => 5))))]

/-- The layer on dealt shares gives these answers. -/
theorem engine_opens : Says (engine line bpar ((deal line bpar.cor 77).on src)) opening := by
  walks [opening, engine, parties, onCall, onList, checkEach, lookup, who, tags, deal, src, bpar, rq, readAll, read1, Cache.keep, Cache.val,
    Vis.at, Vis.fix, Par.share, Par.ent, com, has_code, value, lst]

/-- The simulator on the resource for openings gives the same answers. -/
theorem sim_opens : Says ((sim line bpar.cor Unit Nat).on ((box bpar).on src)) (opening ++ [adv (.inr (.inl (.inr ()))) (.inr (.inl (.inr 4)))]) := by
  walks [opening, sim, step, getLog, box, BSt.Asked, src, bpar, rq, readAll, read1, Cache.keep, Cache.val,
    Vis.at, Vis.fix, Par.entry, com, has_code, lst, List.cons_append, List.nil_append]

/-- A delivery to a corrupt party is refused with no call below, whatever its state. -/
theorem corrupt_receiver (s) (v : Vis Int) (r : Req Nat Nat Int Int) (e) : (parties (Pb := Nat) line bpar).net s (9, r, e) = .ret (false, s) ∧
    step line bpar.cor Unit Nat v (.inl (9, r, e)) = .ret (.inl false, v) := ⟨rfl, rfl⟩

end Frm.Test.Lay
