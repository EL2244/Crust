import MoulinMajority.Proof.LinkHpairBase
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup}

abbrev Rest := Bytes × Bytes
abbrev may (M : ℕ) : Fin M → Rest → Prop := fun _ _ => True
abbrev KReply (M : ℕ) : Keyed.Call Common.Dig (may M) → Type := Keyed.Call.Reply (N := Common.Dig) (fun _ : Rest => Stream) (may M)
abbrev LA := Two Cell.Ans Names.Ans
abbrev Kp (M : ℕ) := Prog (Keyed.Call Common.Dig (may M) ⊕ (Cell ⊕ Names)) (Two (KReply M) LA)
abbrev Bc (M : ℕ) := Keyed.Cell Common.Dig (Fin M) Rest
abbrev Bp (M : ℕ) := Prog ((Cell ⊕ Names) ⊕ Bc M) (Two LA (Keyed.Cell.Ans fun _ : Rest => Stream))
abbrev νL := laws Cell.law Names.law
abbrev νB (M : ℕ) := laws νL (Keyed.Cell.law (N := Common.Dig) (H := Fin M) fun _ : Rest => unif Stream)
def toDig (key : Bytes) : Common.Dig := fun i => key.getD i 0
theorem toDig_ofFn (v : Common.Dig) : toDig (List.ofFn v) = v := funext fun i => by
  rw [toDig, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem ofFn_toDig {key : Bytes} (h : key.length = 64) : List.ofFn (toDig key) = key :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun i u v => by rw [List.getElem_ofFn, toDig, List.getD_eq_getElem _ _ v]
variable (M : ℕ)
def upto : (z : Cell ⊕ Names) → Lv (LA z)
  | .inl (.own (κ, c, w, y)) => if κ = 1 ∧ M ≤ c then bytesOf (.pair c) >>= fun b => pub (.prf b w y) else own (κ, c, w, y)
  | .inr (.pair _) => pure (0 : Common.Dig)
  | z => call z
def boxed : (z : Cell ⊕ Names) → Kp M (LA z)
  | .inl (.own (κ, c, w, y)) => if κ = 1 then (if h : c < M then .ask (.inl (.eval ⟨c, h⟩ (w, y) trivial)) .ret
      else .ask (.inr (.inr (.pair c))) fun v => .ask (.inl (.ask v (w, y))) .ret) else .ask (.inr (.inl (.own (κ, c, w, y)))) .ret
  | .inl (.pub (.prf key w y)) => if key.length = 64 then .ask (.inl (.ask (toDig key) (w, y))) .ret
      else .ask (.inr (.inl (.pub (.prf key w y)))) .ret
  | .inr (.pair _) => pure (0 : Common.Dig)
  | z => .ask (.inr z) .ret
def spot (late : Bool) : Cell ⊕ Names → (Cell ⊕ Names) ⊕ Bc M
  | z@(.inl (.own (κ, c, w, y))) => if h : late ∧ κ = 1 ∧ c < M then .inr (.own ⟨c, h.2.2⟩ (w, y)) else .inl z
  | z@(.inl (.pub (.prf key w y))) => if key.length = 64 then .inr (.base (toDig key) (w, y)) else .inl z
  | z@(.inr (.pair c)) => if h : ¬ late ∧ c < M then .inr (.name ⟨c, h.2⟩) else .inl z
  | z => .inl z
def read (late : Bool) : (z : Cell ⊕ Names) → Bp M (LA z)
  | .inl (.own (κ, c, w, y)) => if h : late ∧ κ = 1 ∧ c < M then .ask (.inr (.own ⟨c, h.2.2⟩ (w, y))) .ret
      else .ask (.inl (.inl (.own (κ, c, w, y)))) .ret
  | .inl (.pub (.prf key w y)) => if key.length = 64 then .ask (.inr (.base (toDig key) (w, y))) .ret
      else .ask (.inl (.inl (.pub (.prf key w y)))) .ret
  | .inr (.pair c) => if h : ¬ late ∧ c < M then .ask (.inr (.name ⟨c, h.2⟩)) .ret else .ask (.inl (.inr (.pair c))) .ret
  | z => .ask (.inl z) .ret
def back : (Cell ⊕ Names) ⊕ Bc M → Cell ⊕ Names
  | .inl z => z | .inr (.own h x) => .inl (.own (1, h, x.1, x.2)) | .inr (.base n x) => .inl (.pub (.prf (List.ofFn n) x.1 x.2))
  | .inr (.name h) => .inr (.pair h)
theorem back_spot (late : Bool) : LeftInverse (back M) (spot M late) := by
  rintro (((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _) <;> try rfl
  · rw [spot]; split_ifs with h
    exacts [by rw [back, ofFn_toDig h], rfl]
  · rw [spot]; split_ifs with h
    exacts [by obtain ⟨-, rfl, -⟩ := h; rfl, rfl]
  · rw [spot]; split_ifs <;> rfl
theorem read_spot (late : Bool) (z : Cell ⊕ Names) : ∃ (z' : (Cell ⊕ Names) ⊕ Bc M) (m : _ → LA z), spot M late z = z' ∧
    (νB M z').map m = νL z ∧ read M late z = m <$> call z' := by
  have side (z) (a : spot M late z = .inl z) (b : read M late z = .ask (.inl z) .ret) : ∃ (z' : (Cell ⊕ Names) ⊕ Bc M) (m : _ → LA z),
      spot M late z = z' ∧ (νB M z').map m = νL z ∧ read M late z = m <$> call z' := ⟨.inl z, id, a, PMF.map_id _, b⟩
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _ <;> try exact side _ rfl rfl
  · by_cases h : key.length = 64
    exacts [⟨.inr (.base (toDig key) (w, y)), id, if_pos h, PMF.map_id _, if_pos h⟩, side _ (if_neg h) (if_neg h)]
  · by_cases h : late ∧ κ = 1 ∧ c < M
    exacts [⟨.inr (.own ⟨c, h.2.2⟩ (w, y)), id, dif_pos h, PMF.map_id _, dif_pos h⟩, side _ (dif_neg h) (dif_neg h)]
  · by_cases h : ¬ late ∧ c < M
    exacts [⟨.inr (.name ⟨c, h.2⟩), id, dif_pos h, PMF.map_id _, dif_pos h⟩, side _ (dif_neg h) (dif_neg h)]
theorem read_prf (late : Bool) (v : Common.Dig) (w y) :
    read M late (.inl (.pub (.prf (List.ofFn v) w y))) = .ask (.inr (.base v (w, y))) .ret := by
  rw [read, if_pos (List.length_ofFn ..), toDig_ofFn]
theorem early_eq (z : Cell ⊕ Names) : (boxed M z).serve (Hop.under LA (Key.earlyCall (may M))) () = (·, ()) <$> (upto 0 z).via (read M false) := by
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _ <;> try rfl
  · rw [boxed, show ∀ N, upto N (.inl (.pub (.prf key w y))) = call _ from fun _ => rfl, via_call, read]; split_ifs <;> rfl
  · rw [boxed, upto]
    by_cases h : κ = 1
    · rw [if_pos h, if_pos ⟨h, Nat.zero_le _⟩]
      show _ = (·, ()) <$> (read M false (.inr (.pair c)) >>= fun v => read M false (.inl (.pub (.prf (List.ofFn v) w y))) >>= pure)
      simp only [read_prf]; rw [read]
      by_cases u : c < M
      · rw [dif_pos u, dif_pos ⟨by simp, u⟩]; rfl
      · rw [dif_neg u, dif_neg fun v => u v.2]; rfl
    · rw [if_neg h, if_neg fun u => h u.1]
      show _ = (·, ()) <$> (read M false (.inl (.own (κ, c, w, y))) >>= pure)
      rw [read, dif_neg (by simp)]; rfl
theorem late_eq (z : Cell ⊕ Names) : (boxed M z).serve (Hop.under LA (Key.lateCall (may M))) [] = (·, []) <$> (upto M z).via (read M true) := by
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ | _) | _ | c | _ <;> try rfl
  · rw [boxed, show ∀ N, upto N (.inl (.pub (.prf key w y))) = call _ from fun _ => rfl, via_call, read]; split_ifs <;> rfl
  · rw [boxed, upto]
    by_cases h : κ = 1 ∧ M ≤ c
    · rw [if_pos h, if_pos h.1, dif_neg h.2.not_gt]
      show _ = (·, []) <$> (read M true (.inr (.pair c)) >>= fun v => read M true (.inl (.pub (.prf (List.ofFn v) w y))) >>= pure)
      simp only [read_prf]; rw [read, dif_neg (by simp)]; rfl
    · rw [if_neg h]
      show _ = (·, []) <$> (read M true (.inl (.own (κ, c, w, y))) >>= pure)
      rw [read]
      by_cases u : κ = 1
      · have l : c < M := not_le.1 fun v => h ⟨u, v⟩
        rw [if_pos u, dif_pos l, dif_pos ⟨rfl, u, l⟩]; rfl
      · rw [if_neg u, dif_neg fun v => u v.2.1]; rfl
variable (k : Kit G)
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit (KReply M) Bool where
  σ := HiddenStore G × Log
  Z := Cell ⊕ Names
  V := LA
  ν := νL
  first _ := begin k
  host x s := (noted k (level k 4) x s).via (boxed M)
  last b s := pure (Log.verdict b s)
def mid : SecGame G := .on νL (begin k) (fun x s => (noted k (level k 4) x s).via (upto M)) fun b s => pure (Log.verdict b s)
theorem box_eq {τ : Type} {t : τ} {h} (late : Bool) (N : ℕ)
    (e : ∀ z, (boxed M z).serve (Hop.under LA h) t = (·, t) <$> (upto N z).via (read M late)) (C : Caller G) :
    (Hop.box (Keyed.Cell.law fun _ => unif Stream) t h fun _ => True).chance ((layer M k).run C) = (mid N k).chance C := by
  rw [mid, ← renamed (ν' := νB M) (read M late) (spot M late) (back_spot M late).injective (read_spot M late)]
  refine atop (layer M k) _ rfl (fun x s => ?_) (fun _ _ => rfl) C
  exact (Hide.serve_via (boxed M) (Hop.under LA h) _ t).trans ((serve_const e _).trans (congrArg _ (via_via ..).symm))
theorem early_mid (C : Caller G) : (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) = (mid 0 k).chance C := by
  have e : Keyed.early (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) () (Key.earlyCall (may M)) fun _ => True := by unfold Keyed.early; congr 1
  rw [e]; exact box_eq M k false 0 (early_eq M) C
theorem late_mid (C : Caller G) : (Keyed.late (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) = (mid M k).chance C := by
  have e : Keyed.late (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) [] (Key.lateCall (may M)) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [Key.lateCall, Key.shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e]; exact box_eq M k true M (late_eq M) C
end MoulinMajority.Linking.Hpair
