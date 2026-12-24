import Potluck.Static.Defs
import Potluck.Threshold.Core
import Potluck.Threshold.Assemble
import Faest.Proof.TreeOpen
/-! MAC keys given one MAC, and the nodes that a signature shows. -/
namespace Faest.Static.Tick
open Prog hiding pure bind
open Group (Sid Coins put)
open Thr (ex val under)
open Thr.Hid (tweak get_ofFn vext put_put put_comm)
set_option linter.unusedSectionVars false

section
variable {ι X : Type} [DecidableEq ι] [Enum X] [Inhabited X]

/-- Average over independent uniform values at the listed places. -/
def tape : List ι → ((ι → X) → Rat) → Rat
  | [], F => F fun _ => default
  | i :: l, F => tape l fun ω => avg fun c => F (put ω i c)

theorem tape_mono (l : List ι) {F G : (ι → X) → Rat} (h : ∀ ω, F ω ≤ G ω) : tape l F ≤ tape l G := by
  induction l generalizing F G with
  | nil => exact h _
  | cons i l ih => exact ih fun _ => avg_mono fun _ => h _
theorem tape_congr (l : List ι) {F G : (ι → X) → Rat} (h : ∀ ω, F ω = G ω) : tape l F = tape l G := congrArg _ (funext h)
theorem tape_le (l : List ι) {F : (ι → X) → Rat} {a} (h : ∀ ω, F ω ≤ a) : tape l F ≤ a := by
  induction l generalizing F with
  | nil => exact h _
  | cons i l ih => exact ih fun _ => avg_le fun _ => h _
theorem tape_add (l : List ι) (F G : (ι → X) → Rat) : tape l (fun ω => F ω + G ω) = tape l F + tape l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih => simp only [tape, avg_add, ih]
theorem tape_avg {Y : Type} [Enum Y] (l : List ι) (F : Y → (ι → X) → Rat) :
    tape l (fun ω => avg fun e => F e ω) = avg fun e => tape l (F e) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => simp only [tape]; rw [← ih]; exact tape_congr _ fun _ => avg_comm _
theorem tape_expect {Y : Type} (p : Prog Sig.empty Y) (l : List ι) (F : Y → (ι → X) → Rat) :
    tape l (fun ω => p.expect fun e => F e ω) = p.expect fun e => tape l (F e) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => simp only [tape]; rw [← ih]; exact tape_congr _ fun _ => (expect_avg_comm _ _).symm
theorem tape_again {l : List ι} {i} (h : i ∈ l) (F : (ι → X) → Rat) :
    tape l F = tape l fun ω => avg fun c => F (put ω i c) := by
  induction l generalizing F with
  | nil => cases h
  | cons j l ih =>
    simp only [tape]
    by_cases e : i = j
    · subst e; simp only [put_put, avg_const]
    · rw [ih ((List.mem_cons.1 h).resolve_left e)]
      refine tape_congr _ fun ω => ?_
      rw [avg_comm]; simp only [put_comm _ _ _ e]
end

variable {G : Group} [GF.IsField G.C.P.lam]

abbrev Cs (G : Group) := Vector (Coins G) G.n

/-- Choose `β` so that the MAC of `(a, μ)` is `m`. -/
def pin1 (a : Vector G.K 7) (mu : G.C.Mu) (m : G.K) (c : Coins G) : Coins G :=
  { c with β := m + G.mac { c with β := 0 } a mu }
def pin (a : Vector G.K 7) (mu : G.C.Mu) (m : Vector G.K G.n) (c : Cs G) : Cs G := .ofFn fun i => pin1 a mu m[i] c[i]

theorem mac_pin1 (a mu m) (c : Coins G) (b nu) : G.mac (pin1 a mu m c) b nu = m + (G.mac c a mu + G.mac c b nu) := by
  unfold pin1 Group.mac
  exact (by intros; grind : ∀ m β a b c d e f : G.K,
    m + (0 + a + b + c) + d + e + f = m + (β + a + b + c + (β + d + e + f))) _ _ _ _ _ _ _ _

theorem mac_pin (a mu m) (c : Cs G) (i : G.Party) : G.mac (pin a mu m c)[i] a mu = m[i] := by
  rw [pin, get_ofFn, mac_pin1, GF.add_self, GF.add_zero]

theorem avg_pin (a mu) (F : Cs G → Rat) : avg F = avg fun m => avg fun c => F (pin a mu m c) := by
  have := avg_inj (fun x : Vector G.K G.n × Cs G => (Vector.ofFn fun i => x.2[i].β, pin a mu x.1 x.2)) (by
    rintro ⟨m, c⟩ ⟨m', c'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    refine Prod.ext (vext fun i => ?_) (vext fun i => ?_)
    · show m[i] = m'[i]
      rw [← mac_pin a mu m c, ← mac_pin a mu m' c', h2]
    · have e1 := congrArg (fun v : Vector G.K G.n => v[i]) h1
      have e2 := congrArg (fun v : Cs G => v[i]) h2
      simp only [pin, get_ofFn] at e1 e2
      show c[i] = c'[i]
      have k (m) (c : Coins G) : c = { pin1 a mu m c with β := c.β } := rfl
      rw [k m[i] c[i], e1, e2, ← k]) fun x => F x.2
  simpa only [avg_prod, avg_const] using this.symm

theorem tweak_inj {d c c' : Coins G} (h : tweak d c = tweak d c') : c = c' := by
  cases c; cases c'
  simp only [tweak, Coins.mk.injEq] at h ⊢
  exact ⟨h.1, Thr.Hid.plus_inj h.2.1, Thr.Hid.cancel h.2.2.1, h.2.2.2⟩

theorem guess_le (L : Coins G → G.K) (d : G.K → Coins G) {w : G.K} (hw : w ≠ 0)
    (h : ∀ y c, L (tweak (d y) c) = y * w + L c) (i : G.Party) (m : G.K) :
    (avg fun c : Cs G => ind (m = L c[i])) ≤ 1 / 2 ^ G.C.P.lam := by
  have := avg_ind_le_of_shifts (p := fun c : Cs G => m = L c[i]) (q := fun (y : G.K) (c : Cs G) => y * w + m = L c[i])
    Enum.elems Enum.nodup (List.ne_nil_of_mem (Enum.complete 0)) (fun y c => .ofFn fun j => tweak (d y) c[j])
    (fun y _ a b e => vext fun j => tweak_inj (d := d y) (by simpa only [get_ofFn] using congrArg (fun v : Cs G => v[j]) e))
    (fun y _ c e => by rw [get_ofFn, h, ← e])
    fun y _ y' _ c e e' => GF.mul_right_cancel hw (Thr.Hid.cancel (e.trans e'.symm))
  rwa [show (Enum.elems : List G.K).length = _ from card_gf _, Rat.natCast_pow] at this

/-- The MAC keys, given what has been issued. -/
def fix : Option (Issued G) → Cs G → Cs G
  | none, c => c
  | some x, c => pin x.a x.mu x.macs c

theorem forge_le {o : Option (Issued G)} {a mu} (h : ∀ x, o = some x → ¬(mu = x.mu ∧ a = x.a)) (i : G.Party) (m) :
    (avg fun c : Cs G => ind (m = G.mac (fix o c)[i] a mu)) ≤ 1 / 2 ^ G.C.P.lam := by
  cases o with
  | none =>
    exact guess_le (G.mac · a mu) (fun e => { G.noCoins with β := e }) (w := 1)
      (Ne.symm (GF.zero_ne_one_of_pos GF.IsField.pos))
      (fun y c => by rw [Thr.Hid.mac_tweak, Thr.Hid.mac_const, GF.mul_one, GF.add_comm]) i m
  | some x =>
    obtain ⟨j, f, hf, hm⟩ := Thr.Hid.exists_coord (h x rfl)
    let d (e : G.K) : Coins G := ⟨G.zeros, .ofFn fun l => if l.val = j then e else 0, 0, G.zeros⟩
    have md (e b nu) : G.mac (d e) b nu = 0 + e * f b nu := by
      rw [Thr.Hid.mac_eq _ (fun l => if l = j then e else 0) fun _ _ => Vector.getElem_ofFn _, hm]
    simp only [fix, pin, get_ofFn, mac_pin1]
    refine guess_le (fun c => x.macs[i] + (G.mac c x.a x.mu + G.mac c a mu)) d
      (fun z => hf (GF.add_eq_zero_iff.1 z)) (fun y c => ?_) i m
    simp only [Thr.Hid.mac_tweak, md]
    exact aux _ _ _ _ _ _
where aux (m p q y u v : G.K) : m + (p + (0 + y * u) + (q + (0 + y * v))) = y * (u + v) + (m + (p + q)) := by grind

variable (H : Query → G.C.Ans) (pk : PK G.C.P)

def ivOf (pub : G.C.Pub) : BitVec 128 := val H (G.C.hash .H4 (G.C.zH4 pub.ivpre (val H (G.C.label pk))) 128)

theorem fresh_keys (k) : All (fun p : G.C.Presig => ∃ r, p.keys = G.C.fullKeys (ivOf H pk p.pub) r)
    (under H (G.C.freshPresig k pk)) := by
  simp only [under, Ctx.freshPresig, Ctx.preSign, bind_eq, pure_eq, lift_bind, lift_pure]
  refine Thr.Asm.skip fun r => Thr.Asm.skip fun ivpre => ?_
  refine All.bind (P := (· = val H (G.C.label pk))) (show val H (G.C.label pk) = _ from rfl) fun lbl e1 => ?_
  refine All.bind (P := (· = val H (G.C.hash .H4 (G.C.zH4 ivpre lbl) 128)))
    (show val H (G.C.hash .H4 (G.C.zH4 ivpre lbl) 128) = _ from rfl) fun iv e2 => ?_
  iterate 5 refine Thr.Asm.skip fun _ => ?_
  refine all_pure.2 ⟨r, ?_⟩
  simp only [ivOf, ← e1, ← e2]

def shownOf (p : G.C.Presig) (mu : G.C.Mu) : Shown G :=
  (val H (G.C.challenge p.pub.ch2 p.a mu)).map fun c => (c, visible G c.1 (G.nodesOf p))

theorem take_ofFn {α : Type} {l : List α} {n} (h : l.length ≤ n) (d : α) :
    (Vector.ofFn fun t : Fin n => l.getD t d).toList.take l.length = l := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [h2]

theorem shown_finish (hP : Ctx.ParamsOK G.C.P) {p : G.C.Presig} {iv r} (h : p.keys = G.C.fullKeys iv r) (mu) :
    (val H (G.C.finish p mu)).map (shownBy G iv) = shownOf H p mu := by
  rw [Thr.Hid.val_finish, shownOf]
  have adm (c) (e : val H (G.C.challenge p.pub.ch2 p.a mu) = some c) := Thr.Hid.grind_adm H _ _ _ _ _ e
  generalize val H (G.C.challenge p.pub.ch2 p.a mu) = o at adm
  cases o with
  | none => rfl
  | some c =>
    have hl := ((Ctx.admissible_iff hP c.1).1 (adm c rfl)).2
    simp only [Option.map_some, shownBy, Ctx.assemble, visible, Group.nodesOf, get_ofFn, h]
    refine congrArg some (congrArg _ (congrArg _ (funext fun j => ?_)))
    split; · rfl
    next hh =>
    refine congrArg _ (Ctx.openedKeys_honest hP iv r _ ?_ (by omega) (Bool.eq_false_iff.2 hh))
    have := take_ofFn (l := (G.C.revealed (c.1.setWidth _)).map fun α => (G.C.fullKeys iv r).getD α 0)
      (n := G.C.P.Topen) (by rwa [List.length_map]) 0
    rwa [List.length_map] at this

end Faest.Static.Tick
