import Coordinator.LLineE
/-! No honest party is named on its line. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop} {rd : List Nat → Line}
  {O : Oracle} {o : Ops} {c : Lot} {l : Line} {P : SP} {F : Ledger} {w : World Store}
theorem runL_gives (hR : Refines code room Rep) (hI : Ids Rep) (hF : ∀ U hd a b, room U hd a b → fits U hd a b) (hC : BatchCoords J RepB Run)
    {W hW E pad Ω s t b gs fs u} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (r : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (q : List Nat) (l : Line) :
    ∃ v, Gives (oracleOf Ω E pad) (runL code J W w l) v ∧ (v.1 = true → Clash Ω (asks Ω (ghostL W q w v))) := by
  have T := tied Ω hE hp
  obtain ⟨bf, a₀, w₀, x, g₀, s₀, e₀, bg₀⟩ := start_along hR hE hp r l
  obtain ⟨f, hd, bg⟩ : ∃ f hd, ∀ P, x = some P → Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P := by
    cases x with
    | none => exact ⟨noFile, JPf.Bat.batchHead 0 noFile [], nofun⟩
    | some P => obtain ⟨f, hd, k⟩ := bg₀ P rfl; exact ⟨f, hd, fun _ e => Option.some.inj e ▸ k⟩
  obtain ⟨w', g₁, s₁, b₁⟩ := line_along hR T g₀ s₀ e₀ l.p.1 f hd (fun u => (l.ys.take 20).getD u []) l.n
  have quiet := fun P e F p v => quiet_of (a := q) (v := v) (F := F) (p := p) (bg P e)
  generalize ec : (⟨W, hW, l.p.1, f, hd⟩ : Lot) = c at *
  have eW : c.W = W := ec ▸ rfl
  have eU : setup W hW = c.U := ec ▸ rfl
  generalize opsOf Ω E = o at *
  generalize oracleOf Ω E pad = O at *
  generalize ea : (tab (l.n + 1) fun u => x.elim [] fun P => ansAt o c P l.y u) = as at g₁
  have ag : ∀ u, u ≤ l.n → as.getD u [] = x.elim [] fun P => ansAt o c P l.y u := fun u m => by rw [← ea, tab_get, if_pos (by omega)]
  have ab : ∀ u, IsBytes (as.getD u []) := fun u => by rw [← ea, tab_get]; split; exact b₁ u (by omega); exact nofun
  obtain ⟨a₁, w₁, g₂, e₁, f₁, -⟩ := call_along hR T s₁ (e := .handed) (by decide) l.hand
  obtain ⟨a₂, w₂, g₃, e₂, f₂, -⟩ := call_along hR T s₁ (e := .close) (by decide) []
  have hb : ∀ {e a inp}, e ∈ [Entry.first, .step, .handed, .close] → a = (x.map fun P => stAt o c P l.y l.n).elim [] (fun P =>
      outOf (call o (setup W hW) P e inp []).1) → IsBytes ([] ++ [a]).flatten := fun m e => by
    rw [e, List.nil_append, List.flatten_singleton]; cases x; exact nofun; exact (plain_call (s₁.2.1 _ rfl) m _).2.1
  let R : Record := ⟨l.task.nat, ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1.take 8812 ++ [(l.junk (2 ^ 25)).val], l.xs.map (·.nat), l.junk⟩
  have bx : ∀ y ∈ R.xs, IsBytes y := fun y m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact bytes_nat _
  obtain ⟨z, g₄, z1, z2, z3, z4, z5⟩ := ledger_gives hC T R (bytes_nat _) (JPf.bytes_app (fun y m => bf y (List.mem_of_mem_take m))
    (JPf.bytes_cons (Fin.isLt _) nofun)) bx
  obtain ⟨xb, rb, eb⟩ : ∃ xb, RepB o xb z.phaseCoord.1 ∧ ∀ P, x = some P → xb = (ledgerAt o c (R.xs.take 20)).map (c, ·) := by
    cases x with
    | some P => exact ⟨_, z4 c (by have := (bg P rfl).reads (l.junk (2 ^ 25)).val; rwa [eW] at this), fun _ _ => rfl⟩
    | none => exact if k : ∃ c : Lot, c.Reads R.task R.file then ⟨_, z4 _ k.choose_spec, nofun⟩ else ⟨_, z5 k, nofun⟩
  have kl : l.k % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize eb' : (as.getD 1 []).drop ((as.getD 1 []).length - l.bound W) = binds
  have bb : IsBytes binds := fun y m => ab 1 y (List.mem_of_mem_drop (eb' ▸ m))
  have bk : IsBytes (if l.kept then binds else []) := by split; exact bb; exact nofun
  have bt : ∀ P, x = some P → 1 ≤ l.n → binds = bindsAt o c P l.y := fun P e m => by
    rw [← eb', ag 1 m, e, ← eW, (bg P e).nums.2.2.1]; rfl
  have g₅ := look_gives (hC.form O o T xb z.phaseCoord _ _ false _ _ rb z2 z3 (ab l.n) kl (bytes_nat l.tags) bk)
  have g₆ := look_gives (hC.form O o T xb z.phaseCoord _ _ true [] [] rb z2 z3 (hb (by decide) e₁) kl nofun nofun)
  have g₇ := look_gives (hC.load O o T xb z.phaseCoord _ _ _ _ _ rb z2 z3 (bytes_nat (l.zs.getD 18 [])) kl (bytes_nat (l.sums.getD 20 [])) (ab l.n) (bytes_nat l.sym))
  obtain ⟨z₃, r₃, g₈⟩ := run_gives (s := blank l.a (.replicate l.b 0)) (hC.tell O o T xb _ l.a l.b _ _ _ _ rb (hb (by decide) e₂) kl (bytes_nat l.shut) bb)
  generalize ev : (xb.map fun y => (y, tell o y.1 y.2 (fits y.1.U y.1.hd l.a l.b) (y.1.at (l.k % 256)) ([] ++ [ansOf a₂]).flatten l.shut.nat binds)) = v at r₃ g₈
  have tv : ∀ P F, x = some P → xb = some (c, F) → v = some ((c, F), tell o c F (fits c.U c.hd l.a l.b) P.i
      (outOf (call o c.U (stAt o c P l.y l.n) .close [] []).1) l.shut.nat binds) := fun P F e e' => by
    rw [← ev, e', e₂, e, List.nil_append, List.flatten_singleton, eU, ← (bg P e).nums.1]; rfl
  generalize ex : (v.bind fun v => v.2.2.map (v.1.1, v.1.2, ·)) = x₀ at r₃
  obtain ⟨v₄, xr, g₉, f₃, f₄, -, r₄, tw, z₄⟩ := walk_gives (W := W) (l := l) hC T ab (v := (_, { blank l.a (.replicate l.b 0) with phaseCoord := z₃ })) r₃ rfl
    (Tw := fun u y => ∀ P F, x = some P → xb = some (c, F) → Good o c l P F → (∀ k, y = some k → ∃ Y, k = (c, F, Y) ∧
      At o c P l.y (fun u => (l.sums.getD u []).nat) F u Y) ∧ (l.zs = l.ys.take 20 → x₀.isSome → y.isSome))
    (fun P F e e' g => ⟨fun k m => by
      rw [← ex, tv P F e e'] at m
      obtain ⟨Y, m', rfl⟩ := Option.map_eq_some_iff.1 m
      exact ⟨Y, rfl, (g.told _ (bt P e)).2.2.1 Y m'⟩, fun _ => id⟩) (Q := ∃ P F, x = some P ∧ xb = some (c, F) ∧ Good o c l P F) (min l.n 16)
    (fun u y m h => by
      by_cases k : ∃ P F, x = some P ∧ xb = some (c, F) ∧ Good o c l P F
      case neg => exact ⟨[], fun _ => false, fun P F e e' g => absurd ⟨P, F, e, e', g⟩ k⟩
      obtain ⟨P, F, e, e', g⟩ := k
      cases y with
      | none => exact ⟨[], fun _ => false, fun P F e e' g => ⟨nofun, (h P F e e' g).2⟩⟩
      | some y =>
        obtain ⟨Y, rfl, a⟩ := (h P F e e' g).1 _ rfl
        obtain ⟨aux, ok, a1, a2⟩ := at_step g.sent g.last g.far g.quiet (by omega) (by omega) a
        refine ⟨aux, ok, fun P' F' d d' _ => ?_⟩
        cases e.symm.trans d; cases e'.symm.trans d'
        refine ⟨fun k m => ?_, fun d _ => Option.isSome_map.trans (a2 (by rw [d]))⟩
        obtain ⟨Y', m', rfl⟩ := Option.map_eq_some_iff.1 m
        exact ⟨Y', rfl, a1 Y' m'⟩)
    (fun u y m h ⟨P, F, e, e', g⟩ ⟨k, t, d1, d2, d3⟩ => by
      obtain ⟨Y, rfl, a⟩ := (h P F e e' g).1 k d1
      rw [ag _ (by omega), e, ← eW, (bg P e).nums.2.2.2.1] at d2 d3
      exact d3 (a.2.2.2.1 t d2 ▸ hash_gives ..))
  have g₁₀ := look_gives (hC.form O o T xb z.phaseCoord _ _ false _ _ rb z2 z3 (bytes_nat l.fake) kl (bytes_nat l.tags) bk)
  obtain ⟨z₅, -, g₁₁⟩ := same_gives (W := W) (l := l) hC T r₄ (l.n + 1) (bytes_nat l.fake)
  obtain ⟨o₀, g₁₂, p₀⟩ := opens_gives (l := l) T (x := sumOf (tab l.g fun u => cut l.shut.nat (64 * u) 64)) (y := cut ((w'.procs[w.procs.length]?.map (·.store.1)).getD []) 9216 64)
    (a := ([] ++ [ansOf a₂]).flatten.drop (128 * l.g)) (Hon.ib_sumOf fun y m => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact fun v m => bytes_nat _ v (List.mem_of_mem_drop (List.mem_of_mem_take m))) true
  obtain ⟨o₁, g₁₃, p₁⟩ := opens_gives (l := l) T (y := cut ((w'.procs[w.procs.length]?.map (·.store.1)).getD []) 9280 64)
    (a := l.core W (l.n + 1) (as.getD l.n [])) (bytes_nat (l.sums.getD (l.n + 1) [])) false
  obtain ⟨y, g, k⟩ := runL_chain (r := R) rfl eb' (by rw [tab_all _ []]; exact g₁) (along_snoc (cs := []) rfl g₂) (along_snoc (cs := []) rfl g₃) g₄ g₅ g₆ g₇ g₈ g₉
    g₁₀ g₁₁ g₁₂ g₁₃
  refine ⟨_, g, fun lost => Classical.byContradiction fun no => ?_⟩
  obtain ⟨y, m, rfl⟩ | lost := k lost
  · simp [f₁, f₂, z1, f₃, f₄] at m
  cases x with
  | none =>
    have an := ag l.n (Nat.le_refl _)
    exact lost.2.2.2.elim (fun k => k (congrArg (· :: []) (bit_neg fun ⟨_, _, k⟩ => k.2.1 an))) fun k => by have := k.1; rw [an] at this; cases this
  | some P =>
  obtain ⟨-, -, ⟨-, e⟩ | ⟨Q, q1, q2⟩⟩ := s₁
  · cases e
  rw [List.nil_append, List.flatten_singleton, e₂, eU] at p₀
  rw [List.nil_append, List.flatten_singleton, e₁, eU] at lost
  rw [q1] at p₀ p₁
  subst eW ex
  exact not_lost (bg P rfl) (hF _ _ _ _ (bg P rfl).start.2.2) ⟨rfl, rfl⟩ ea (eb P rfl) (fun F e => quiet P rfl F _ _ (hC.ths _ _ _ _ (e ▸ rb)) no) (bt P rfl)
    (fun _ => hI _ _ _ _ _ _ q2) (tv P · rfl) (tw P · rfl) (fun F e g => z₄ ⟨P, F, rfl, e, g⟩) p₀ p₁ lost
theorem lines_of (hR : Refines code room Rep) (hI : Ids Rep) (hF : ∀ U hd a b, room U hd a b → fits U hd a b) (hC : BatchCoords J RepB Run) :
    Lines code J (reduceB _ code room) := fun rd =>
  batch_bound hR (core := coreN code J rd) (bad := fun _ _ _ x => x.1) (ghost := ghostL) coreN_eq
    (fun _ _ _ _ _ _ k => ((ask_budget k).bind fun _ => runL_budget hR hC ..).mono (by omega)) ghostL_few
    fun _ _ _ _ _ hE hp a _ _ _ _ _ _ _ r B => ask_always B fun x =>
      let ⟨_, g, k⟩ := runL_gives hR hI hF hC hE hp r a (rd x); .of_gives g fun v => .inl (k v)
end Threshold.Moulin.Out.L
