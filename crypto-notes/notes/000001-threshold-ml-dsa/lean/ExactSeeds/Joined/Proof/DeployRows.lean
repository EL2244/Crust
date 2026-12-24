import ExactSeeds.Joined.Statement.Deployed
/-! # A moved program computes the same rows -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Deploy
open Classical Finset Function Common Move
open SeedEngine (Setting)
open SeedEngine.Setting (Program)

variable {E : Setting} {C : Finset E.H} {k : SeedEngine.Kind E.H E.σ} (P : E.Program)

/-! ## There and back -/
theorem form_back (φ : E.Form k) : form (E := setting E C) E.corrupt (form C φ) = φ := by
  obtain ⟨a, b⟩ := φ
  simp only [form, List.map_map]
  exact congrArg₂ _ (List.map_id'' (fun _ => rfl) _) (List.map_id'' (fun _ => rfl) _)
theorem role_back (r : E.Role k) : role (E := setting E C) E.corrupt (role C r) = r := by
  cases r <;> simp only [role, form_back, List.map_map]
  exact congrArg (fun l => Setting.Role.sum _ _ l _ _) (List.map_id'' (fun _ => rfl) _)
@[simp] theorem leaf_back (l : E.Leaf) : leaf (E := setting E C) E.corrupt (leaf C l) = l := by cases l <;> rfl
@[simp] theorem line_back (l : E.Line) : line (E := setting E C) E.corrupt (line C l) = l := by cases l <;> rfl
@[simp] theorem line_forth (l : (setting E C).Line) : line C (line (E := setting E C) E.corrupt l) = l := by cases l <;> rfl
@[simp] theorem leaf_forth (l : (setting E C).Leaf) : leaf C (leaf (E := setting E C) E.corrupt l) = l := by cases l <;> rfl
theorem coins_back (y : E.Coins) : coins (E := setting E C) E.corrupt (coins C y) = y := funext fun c => by cases c <;> rfl
theorem coins_forth (y : (setting E C).Coins) : coins C (coins (E := setting E C) E.corrupt y) = y := funext fun c => by cases c <;> rfl
theorem map_back {α β : Type} {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) (o : Option α) : (o.map f).map g = o := by
  cases o <;> simp [h]
theorem program_back : program (E := setting E C) E.corrupt (program C P) = P := by
  cases P
  simp only [program]
  congr 1
  · exact funext fun p => role_back _
  · exact funext fun c => map_back (fun y => congrArg (y.1, ·) (form_back y.2)) _
  · exact funext fun s => funext fun c => map_back (fun _ => rfl) _
  · exact funext fun s => funext fun c => map_back (fun _ => rfl) _
  · exact funext fun j => funext fun x => map_back leaf_back _
  · exact funext fun s => funext fun c => map_back (fun _ => by cases c <;> rfl) _
  · exact (List.map_map ..).trans (List.map_id'' line_back _)
  · exact funext fun l => congrArg _ (line_back l)
  · exact funext fun c => funext fun l => by simp only [line_back]; cases c <;> rfl
  · exact funext fun r => funext fun y => (coins_back _).trans (by rw [coins_back])
  · exact funext fun c => funext fun s =>
      map_back (fun l => (List.map_map ..).trans (List.map_id'' (fun _ => by cases c <;> rfl) l)) _

/-! ## Hands, worlds and views, read back -/
def hand (h : (setting E C).Hand) : E.Hand := ⟨h.t, h.vals, h.car, h.las⟩
def world (W : (setting E C).World) : E.World :=
  ⟨hand W.toHand, fun U => let s := W.side U
    ⟨s.nu, s.coin, s.nbit, s.kbit, s.part, fun c i m => element (E := setting E C) E.corrupt c (s.level c i m),
      fun c x => element (E := setting E C) E.corrupt c (s.last c x)⟩⟩
def step (s : (setting E C).Step) : E.Step :=
  ⟨msg (E := setting E C) E.corrupt s.e, coins (E := setting E C) E.corrupt s.coins, s.opened, s.z⟩
def seen (v : (setting E C).Seen) : E.Seen := v.map step
theorem seen_step (v : (setting E C).Seen) (r : ℕ) : (seen v).step r = step (v.step r) := by
  have zero : step (E := E) (C := C) ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    refine congrArg₂ (Setting.Step.mk · · 0 0) (funext fun x => ?_) (funext fun c => by cases c <;> rfl)
    rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _⟩ | ⟨_ | _ | _⟩ | _ <;> rfl
  unfold Setting.Seen.step seen
  split_ifs
  · exact zero.symm
  · rw [List.getElem?_map]
    cases v[r - 1]? with
    | none => exact zero.symm
    | some _ => rfl

variable (o : Option E.H) (h : (setting E C).Hand) (e : E.Replies) (W : (setting E C).World) (v : (setting E C).Seen)
theorem knows_eq (s c) : (program C P).knows s c = P.knows s c := by
  simp only [Program.knows, program, Option.map_map]; rfl
theorem wire_eq (w : E.Wire k) : (program C P).wire (wire C w) o h e = P.wire w o (hand h) e := by
  have : (program C P).within = P.within := by funext U x s c; simp only [Program.within, knows_eq]
  simp only [Program.wire, this]; rfl
theorem linear_eq (ws : List (E.Wire k)) (c) : (program C P).linear (ws.map (wire C)) c o h e = P.linear ws c o (hand h) e := by
  simp only [Program.linear, List.map_map, comp_def, wire_eq]; rfl
theorem masked_eq (p) : (program C P).masked p o h = P.masked p o (hand h) := by
  simp only [Program.masked, program]
  cases P.role p <;> rfl
theorem pub_eq : (program C P).pub e = P.pub e := by
  funext p
  simp only [Program.pub, program]
  cases P.role p <;> rfl
theorem when_eq (p) : (program C P).when (.prog p) = P.when (.prog p) := by
  simp only [Program.when, program]
  cases P.role p <;> rfl
theorem replies_eq : (program C P).replies v = P.replies (seen v) := by
  funext p
  simp only [Program.replies, Program.reply, seen_step, when_eq]; rfl
theorem nbit_eq (j t i) : (program C P).reply v (.nbit j t i) = P.reply (seen v) (.nbit j t i) := by
  simp only [Program.reply, seen_step]; rfl
theorem kbit_eq (j t i) : (program C P).reply v (.kbit j t i) = P.reply (seen v) (.kbit j t i) := by
  simp only [Program.reply, seen_step]; rfl
theorem note_eq (j t) : (program C P).reply v (.note j t) = P.reply (seen v) (.note j t) := by
  simp only [Program.reply, seen_step]; rfl
theorem part_eq (j i) : (program C P).reply v (.part j i) = P.reply (seen v) (.part j i) := by
  simp only [Program.reply, seen_step]; rfl
theorem coin_eq (b) : (program C P).reply v (.coin b) = P.reply (seen v) (.coin b) := by
  simp only [Program.reply, seen_step]; rfl
theorem lam_eq : (program C P).lam v = P.lam (seen v) := by simp only [Program.lam, seen_step]; rfl
theorem chi_eq : (program C P).chi v = P.chi (seen v) := by simp only [Program.chi, seen_step]; rfl
theorem eta_eq (j l) : (program C P).eta j v (leaf C l) = P.eta j (seen v) l := by
  cases l <;> simp only [leaf, Program.eta, Program.hatted, chi_eq, lam_eq, pub_eq, replies_eq]
  rfl
theorem leafBit_eq (j l) : (program C P).leafBit j o W v (leaf C l) = P.leafBit j o (world W) (seen v) l := by
  cases l
  · simp only [leaf, Program.leafBit, replies_eq]
    exact wire_eq P o _ _ _
  all_goals simp only [leaf, Program.leafBit, nbit_eq, kbit_eq]; rfl
theorem partWire_eq (j) : (program C P).partWire j o W v = P.partWire j o (world W) (seen v) := by
  funext i
  simp only [Program.partWire, part_eq]; rfl
theorem stage_eq (j) : (program C P).stage j o W v = P.stage j o (world W) (seen v) := by
  funext i
  simp only [Program.stage, Program.goal, partWire_eq, chi_eq, note_eq, seen_step]; rfl

/-- A row under the other name of its ring. -/
def rowTo : (c : E.Rg) → E.Row (E.ring c).Λ → (setting E C).Row ((setting E C).ring c).Λ
  | .two, r | .odd _, r | .more _, r => ⟨r.prods, r.lin⟩
theorem formRow_eq (c : E.Rg) (ι : k.Into (E.ring c)) (φ : E.Form k) (y) :
    (program C P).formRow (into C c ι) (form C φ) y o h e = rowTo c (P.formRow ι φ y o (hand h) e) := by
  cases c <;> simp only [Program.formRow, form, List.map_map, comp_def, wire_eq, linear_eq] <;> rfl
theorem linkRow_eq (l) : (program C P).linkRow o W v (line C l) = rowTo .two (P.linkRow o (world W) (seen v) l) := by
  cases l with
  | coin b => simp only [line, Program.linkRow, coin_eq]; rfl
  | layer j i =>
    simp only [line, Program.linkRow, stage_eq, partWire_eq]
    by_cases h : j ∈ P.dealers ∧ i.val < SeedEngine.parts (P.layers j) ∧ (P.stage j o (world W) (seen v) i).Ends
    exacts [(if_pos h).trans (by rw [if_pos h]; rfl), (if_neg h).trans (by rw [if_neg h]; rfl)]
  | leaves j =>
    simp only [line, Program.linkRow, stage_eq]
    refine congrArg (Setting.Row.mk []) (if_congr Iff.rfl (funext fun s => congrArg _ (congrArg _ (funext fun x => ?_))) rfl)
    change (((P.leafAt j x).map (leaf C)).map _).getD 0 = _
    cases P.leafAt j x with
    | none => rfl
    | some l => simp only [Option.map_some, eta_eq, leafBit_eq]; cases l <;> rfl
  | _ => rfl
theorem row_eq (c : E.Rg) (l) : (program C P).row c o W v (line C l) = rowTo c (P.row c o (world W) (seen v) l) := by
  have blank : (⟨[], 0⟩ : (setting E C).Row ((setting E C).ring c).Λ) = rowTo c ⟨[], 0⟩ := by cases c <;> rfl
  cases l with
  | place p =>
    simp only [line, Program.row, masked_eq, replies_eq]
    rw [show (program C P).role p = role C (P.role p) from rfl,
      show (program C P).into (E.sort p) c = (P.into _ c).map (into C c) from rfl]
    cases P.role p <;> cases P.into (E.sort p) c <;> first | exact blank | exact formRow_eq P o _ _ c _ _ _
  | claim n =>
    simp only [line, Program.row, replies_eq]
    rw [show (program C P).claim n = (P.claim n).map fun y => (y.1, form C y.2) from rfl,
      show (program C P).into (E.claimSort n) c = (P.into _ c).map (into C c) from rfl]
    cases P.claim n <;> cases P.into (E.claimSort n) c <;> first | exact blank | exact formRow_eq P o _ _ c _ _ _
  | coin b => cases c <;> first | exact linkRow_eq P o W v (.coin b) | rfl
  | layer j i => cases c <;> first | exact linkRow_eq P o W v (.layer j i) | rfl
  | leaves j => cases c <;> first | exact linkRow_eq P o W v (.leaves j) | rfl
theorem omega_eq (c : E.Rg) (l) : (program C P).omega c v (line C l) = element C c (P.omega c (seen v) l) := by
  simp only [Program.omega, seen_step, program, line_back]
  cases c <;> rfl
/-- A list of products under the other name of its ring. -/
def listTo : (c : E.Rg) → List ((E.ring c).Λ × (E.ring c).Λ) → List (((setting E C).ring c).Λ × ((setting E C).ring c).Λ)
  | .two, r | .odd _, r | .more _, r => r
theorem entries_eq (c : E.Rg) (s) : (program C P).entries c o W v s = listTo c (P.entries c o (world W) (seen v) s) := by
  unfold Program.entries
  rw [show (program C P).lines = P.lines.map (line C) from rfl, List.flatMap_map]
  simp only [row_eq, omega_eq]
  cases c <;> rfl
theorem products_eq (c : E.Rg) (s) : (program C P).products c o W v s = listTo c (P.products c o (world W) (seen v) s) := by
  unfold Program.products
  rw [entries_eq, show (program C P).joins c s = (P.joins c s).map (List.map (joined C c)) from rfl]
  cases P.joins c s <;> cases c <;> first | rfl | exact List.map_map ..
end ExactSeeds.Joined.Proof.Deploy
