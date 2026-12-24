import Rime.Mldsa87.Proof.Bound.SmallIdle
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.WitSpec
import Rime.Mldsa87.Proof.Lemmas.OpenerC
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Bound.Idle (Only None Any run_quiet only_sample only_all only_call only_each only_side only_ret)
open Rime.Mldsa87.Bound (Choice lead_some chosen_of)
open Rime.Mldsa87.Bound.Idle (Hosts box_only box_zero host_zero hardKey world junk unit_mass)
namespace Idle
theorem only_right {Q Z Z₀ β : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {S : Q → Prop} {P : β → Prop}
    {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only (Bound.Idle.Below S) P p) :
    Only (Bound.Idle.Below S) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) (f : Forgery G)
theorem only_streamed (rho : Key) (z) (h : Bound.Idle.Below None z) :
    Only (Bound.Idle.Below None) Any (streamed (T := T) rho z) := by
  rcases z with y | e | z | z
  · exact h.elim
  · exact e.elim
  · cases z
    case a rho' =>
      rw [streamed]; split_ifs
      · exact ⟨trivial, fun _ => trivial⟩
      · exact only_each fun _ => only_each fun _ => ⟨trivial, fun _ => trivial⟩
    all_goals exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem dealt_first (i) : Only (Bound.Idle.Below None) (fun y => y.2.1.params = none) ((toDealt T C' ld r).first i) := by
  have up (j) : Only (Bound.Idle.Below Hosts) (fun y => y.2.params = none) ((upper C' ld T r).first j) := by
    refine Bound.Idle.Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
    split_ifs
    · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
    · trivial
  refine (only_right (P := Any) ((only_sample _).map fun _ _ => trivial)).bind fun y _ =>
    ((up y.1).serve (K := Any) (fun x s h _ => ?_) trivial).map fun _ e => e.1
  rcases x with x | e
  · obtain ⟨j, rfl⟩ := h
    exact only_right ((only_side _).map fun _ _ => trivial)
  · exact e.elim
theorem dealt_last (a) (s : (toDealt T C' ld r).σ) (k : s.1.params = none) :
    Only (Bound.Idle.Below None) Any ((toDealt T C' ld r).last a s) := by
  have e : (upper C' ld T r).last a s.1 = .ret none := by
    show alone (OptionT.run (OptionT.mk (pure s.1.params) >>= _)) = _
    rw [k]; rfl
  show Only _ _ (((upper C' ld T r).last a s.1).serve _ _ >>= _)
  rw [e]; exact trivial
theorem planted_only (i) : Only None Any ((planted T C' ld r).run (fun _ => .ret f) i) :=
  run_quiet (planted T C' ld r) (fun s => s.1.1.params = none) i
    ((only_side (patch i.1 i.2.1)).bind fun _ _ =>
      ((dealt_first C' ld r i).via (only_streamed _)).map fun _ e => e)
    (only_ret f) fun a s _ k => (dealt_last C' ld r a s.1 k).via (only_streamed _)
theorem values_only (S : Streamed.Streams T) {B} (b : ∀ i, Only None Any (B i)) (i) : Only None Any (S.toValues.run B i) :=
  run_quiet S.toValues Any i trivial b fun _ _ _ _ => trivial
theorem wide_ret (C : Coding T) (whole : Bool) : (toWide C whole).run (fun _ => .ret f) = fun _ => .ret f := rfl
theorem mat_ret : (toMat T).run (fun _ => .ret f) = fun _ => .ret f := rfl
theorem rec_ret : (toRec T).run (fun _ => .ret f) = fun _ => .ret f := rfl
section
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (w : Wire (setting ρ W)) (whole : Bool)
    (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (f : Forgery (setting ρ W)) (x : Choice ρ Cn)
theorem key_zero : Bound.HardKey (Streamed.signer ρ W) C' ld ((toMat _).run ((toWide (code w) whole).run fun _ => .ret f)) 0 := by
  rw [wide_ret, mat_ret]; exact hardKey C' ld f
theorem head_zero (i) : euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (Streamed.signer ρ W)).run ((toRec _).run
    ((toMat _).run ((toWide (code w) whole).run fun _ => .ret f))))) = 0 := by
  rw [wide_ret, mat_ret, rec_ret]; exact host_zero (G := setting ρ W) f i
theorem typed_only (r i) : Only None Any ((Streamed.flows ρ W).toValues.run ((planted (Streamed.signer ρ W) C' ld r).run
    ((toWide (code w) whole).run fun _ => .ret f)) i) := by
  rw [wide_ret]; exact values_only _ (planted_only C' ld r f) i
attribute [local irreducible] Bound.Idle.Only Layer.run in
theorem boxed_only (r i) : Only None Any ((Share.toBox C').run ((Streamed.flows ρ W).toValues.run
    ((planted (Streamed.signer ρ W) C' ld r).run ((toWide (code w) whole).run fun _ => .ret f))) i) :=
  box_only C' (P := Any) (typed_only w whole C' ld f r) i
attribute [local irreducible] Bound.Idle.Only Layer.run in
theorem hard : Hard w whole C' ld x (fun _ => .ret f) 0 0 0 0 0 :=
  ⟨key_zero w whole C' ld f, fun i => (head_zero w whole f i).le, fun r _ =>
    let ⟨k, s, a, m, n, c⟩ := Bound.Idle.box_zero C' (boxed_only w whole C' ld f r) x
    ⟨k.le, s.le, a.le, fun b => (m b).le, n.le, c.le⟩⟩
end
def wire (ρ : Row) (C h) : Wire (setting ρ (world ρ.n C h)) :=
  ⟨10, "rime/stamped-87/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
theorem wired (ρ : Row) (C h) : Wired (wire ρ C h) 10 "rime/stamped-87/" :=
  have i (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) := fun _ _ e => bytes_inj.1 (List.append_cancel_right e)
  have l (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by simp
  ⟨⟨i _, fun _ _ _ => rfl, i _, l 2560, fun _ => List.length_replicate⟩, l 1536, rfl, rfl⟩
def still {C : Coding T} : Foe C := ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret f⟩
end Idle
open Rime.Mldsa87.Joined.Idle in
theorem idle : Idle := by
  intro whole
  obtain ⟨e, he, t2, n3⟩ : ∃ e ∈ Num.table, e.row.t = 2 ∧ e.row.n = 3 := by decide +kernel
  obtain ⟨n, x, ok, -, -, -, -, -, sh, f1, f2, f3⟩ := chosen_of Box.Wit.openers e he 0 (1 / 2 ^ 382) 10 (by positivity) le_rfl
  obtain ⟨C, h, hc, hh⟩ : ∃ (C : Finset (Fin e.row.n)) (h : Fin e.row.n), #C = 1 ∧ h ∉ C := by
    rw [n3]; exact ⟨{1}, 0, rfl, by decide⟩
  let C' : PieceSet (setting e.row (world _ C h)) := ⟨C, by show #C = e.row.t - 1; rw [hc, t2]⟩
  obtain ⟨ld, l⟩ := lead_some C' ⟨h, hh⟩
  exact ⟨e, he, t2, n3, world _ C h, wire _ C h, C', ld, n, x.O, x.w, still (junk _ (0, [], [])), hc, wired _ C h,
    ⟨hh, subset_rfl, l, by show 2 ^ 24 ≤ _; norm_num, ⟨by show 1 ≤ 2 ^ 68; norm_num, le_rfl⟩,
      fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨by norm_num [Bound.Inside], ⟨unit_mass, fun _ => trivial⟩, fun _ => trivial⟩,
    ⟨ok.2.2.2.1, sh, f1, f2, f3.trans_le (by positivity)⟩, if_pos (.inl (by show e.row.t < e.row.n; omega)), hard _ _ _ _ _ _⟩
end Rime.Mldsa87.Joined
