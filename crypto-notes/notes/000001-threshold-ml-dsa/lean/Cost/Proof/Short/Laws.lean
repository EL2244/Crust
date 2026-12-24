import Cost.Proof.Short.Runs
import ShortLived.Proof.Returns
import ShortLived.Proof.SetsBase
/-! # The programs on the machine's states have the laws of the reductions -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
variable {O : Oracles} {S : Signer} {α' : Type}

/-- The simulated signer around the forger, on the values drawn ahead, an image part and hints. -/
def played (sis : Bool) (A : Adversary S) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Vec 6 Fq) (hs : Fin S.cap → Pair) :
    Prg ((Bytes × List Sig) × ShortLived.Sim) := (A a).serve (simStep S a ⟨keyOf sis t, x.1, x.2, ShortLived.kept S x.2, spread hs⟩) .empty
def seen (cs : ℕ → Fin 256 → ℤ) (hs : Fin S.cap → Pair) (s : Mem S.cap) : ShortLived.Sim :=
  ⟨tableOf s.2.1, s.2.2.1, fun k => if h : k < S.cap then (s.2.2.2 ⟨k, h⟩).map fun e => ⟨e.1, cs k, (hs ⟨k, h⟩).1, e.2⟩ else none⟩
theorem look_hash (T : Written) (x : Bytes) : (look (tableOf T) x).via O.hash = layered O T x := read_hash T x
theorem digest_hash (T : Written) (pk msg) : (digest (look (tableOf T)) pk msg).via O.hash = digest (layered O T) pk msg := by
  simp only [digest, Common.via_bind, look_hash, Common.via_pure]
theorem recompute_hash (T : Written) (pk msg g) : (recompute (look (tableOf T)) pk msg g).via O.hash = recompute (layered O T) pk msg g := by
  simp only [recompute, Common.via_bind, look_hash, digest_hash, Common.via_pure]
theorem accepts_over (T : Written) (pk msg g) : (accepts (look (tableOf T)) 55 pk msg g).via O.hash = accepts (layered O T) 55 pk msg g := by
  simp only [accepts, verify, Common.via_bind, look_hash, recompute_hash, Common.via_pure]
theorem table_cons (T : Written) (x : Bytes) (o : Out) : tableOf ((x, o, blankSig) :: T) = update (tableOf T) x (some o) := by
  funext y
  unfold tableOf
  rw [lookup_cons]
  by_cases h : y = x
  · subst h; simp
  · beta_reduce; rw [update_of_ne h, if_neg h]
theorem keptBy_eq (cs : Fin S.cap → Fin 256 → ℤ) : keptBy S.B cs = fun k : Fin S.cap => ShortLived.kept S (spread cs) k := funext fun k => by
  rw [kept_eq k.isLt, keptAt, keptBy, chosen, spread_fin]
theorem load_seen (x : (Fin S.cap → Out) × (Fin S.cap → Fin 256 → ℤ)) (hs) (s : Mem S.cap) (k : Fin S.cap) (j : Fin 128) :
    load (seen (spread x.2) hs s).sessions k j = loaded (fun k => charge (x.2 k)) s.2.2.2 k j := by
  have sub : range (k + 1) ⊆ range S.cap := range_subset_range.2 k.isLt
  rw [load, loaded, ← sum_wide]
  refine Eq.trans ?_ (sum_subset sub fun i hi hi' => by rw [wide_lt (mem_range.1 hi), if_neg (by simpa using hi')])
  refine sum_congr rfl fun i hi => ?_
  have h : i < S.cap := by have := k.isLt; simp at hi; omega
  rw [wide_lt h, if_pos (by simpa [Nat.lt_succ_iff] using hi)]
  simp only [seen, dif_pos h, spread, lit]
  cases s.2.2.2 ⟨i, h⟩ <;> rfl
theorem host_seen (sis : Bool) (i : Instance) (x : (Fin S.cap → Out) × (Fin S.cap → Fin 256 → ℤ)) (y : Vec 6 Fq × (Fin S.cap → Pair))
    (z : Move S.X S.Off) (s : Mem S.cap) (hs : s.1 = (begun S.B i x y).1) : (fun r => (r.1, seen (spread x.2) y.2 r.2)) <$> hostBy O S sis z s =
      (simStep S i.1 ⟨keyOf sis y.1, spread x.1, spread x.2, ShortLived.kept S (spread x.2), spread y.2⟩ z (seen (spread x.2) y.2 s)).via O.hash := by
  obtain ⟨p, T, t, ss⟩ := s
  obtain rfl : p = _ := hs
  cases z with
  | hash z =>
    simp only [hostBy, simStep, Common.via_map, Functor.map_map, seen, look_hash]
    rw [← overlay_layered (ν := fun z => .pure (O.some z).some)]; rfl
  | key r o => cases t <;> rfl
  | «open» k msg g o =>
    simp only [hostBy, simStep]
    by_cases h : k < S.cap
    · have e : (seen (spread x.2) y.2 ((begun S.B i x y).1, T, t, ss)).sessions k = (ss ⟨k, h⟩).map fun e => ⟨e.1, spread x.2 k, (y.2 ⟨k, h⟩).1, e.2⟩ :=
        dif_pos h
      rw [dif_pos h, e]
      cases t with
      | none => rfl
      | some t =>
        cases e' : ss ⟨k, h⟩ with
        | some e => rfl
        | none =>
          simp only [seen, Option.map_none, Option.elim_some, Option.elim_none, if_pos h, Common.via_bind, digest_hash, Common.via_pure, core,
            Functor.map_map, map_eq_pure_bind]
          rw [LawfulMonad.bind_assoc]
          refine bind_congr fun mu => congrArg Prog.ret ?_
          simp only [opened, begun, keptBy_eq, table_cons, spread, dif_pos h]
          refine congrArg (fun f => (_, ShortLived.Sim.mk _ _ f)) (funext fun j => ?_)
          by_cases u : j = k
          · subst u; simp [dif_pos h]
          · rw [update_of_ne u]
            split_ifs with v
            · rw [update_of_ne fun e => u (congrArg Fin.val e)]
            · rfl
    · have e : (seen (spread x.2) y.2 ((begun S.B i x y).1, T, t, ss)).sessions k = none := dif_neg h
      rw [dif_neg h, e]
      cases t with
      | none => rfl
      | some t => simp only [seen, if_neg h]; rfl
  | answer k =>
    simp only [hostBy, simStep, Common.via_pure, map_pure]
    congr 1
    by_cases h : k < S.cap
    · have e : (seen (spread x.2) y.2 ((begun S.B i x y).1, T, t, ss)).sessions k = (ss ⟨k, h⟩).map fun e => ⟨e.1, spread x.2 k, (y.2 ⟨k, h⟩).1, e.2⟩ :=
        dif_pos h
      have l := load_seen x y.2 ((begun S.B i x y).1, T, t, ss) ⟨k, h⟩
      rw [dif_pos h, e, answered]
      simp only [l]
      obtain e' | ⟨u, e'⟩ := (ss ⟨k, h⟩).eq_none_or_eq_some
      · simp [e']
      · simp only [e', Option.map_some, Option.isSome_some, true_and, begun]; split_ifs <;> rfl
    · have e : (seen (spread x.2) y.2 ((begun S.B i x y).1, T, t, ss)).sessions k = none := dif_neg h
      rw [dif_neg h, e]
theorem host_keeps (sis : Bool) (z : Move S.X S.Off) (s : Mem S.cap) :
    Law.Spends (fun _ => false) (hostBy O S sis z s) 0 fun r _ => r.2.1 = s.1 := by
  cases z with
  | hash z => exact spends_map (G := fun r : Out × Mem S.cap => r.2.1 = s.1) (·, s) (fun _ _ => rfl) (spends_any _)
  | key r o => exact rfl
  | answer k => exact rfl
  | «open» k msg g o =>
    simp only [hostBy]
    split_ifs with h
    · cases s.2.2.1 with
      | none => exact rfl
      | some t =>
        cases s.2.2.2 ⟨k, h⟩ with
        | some e => exact rfl
        | none => exact spends_map (G := fun r : Option S.X × Mem S.cap => r.2.1 = s.1) _ (fun _ _ => rfl) (spends_any _)
    · exact rfl
theorem serve_keeps {α : Type} (sis : Bool) (p : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ s : Mem S.cap, Law.Spends (fun _ => false) (p.serve (hostBy O S sis) s) 0 fun r _ => r.2.1 = s.1 := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s b _ => ih b s
  | ask z k ih =>
    exact fun s => spends_bind' (F := fun r : z.Reply × Mem S.cap => r.2.1 = s.1) (G := fun r : α × Mem S.cap => r.2.1 = s.1)
      (fun r hr => hr ▸ ih r.1 r.2) (host_keeps sis z s)
/-- The run on the machine's states, with a last step that reads what the reduction's state shows. -/
theorem served (sis : Bool) (A : Adversary S) (i : Instance) (x y) {last : Bytes × List Sig → Mem S.cap → Prog O.Q O.R α'}
    {f : (Bytes × List Sig) × ShortLived.Sim → Prg α'}
    (h : ∀ a s, s.1 = (begun S.B i x y).1 → last a s = (f (a, seen (spread x.2) y.2 s)).via O.hash) :
    Ladder.Same ((A i.1).serve (hostBy O S sis) (begun S.B i x y) >>= fun r => last r.1 r.2)
      ((played sis A i.1 (spread x.1, spread x.2) y.1 y.2 >>= f).via O.hash) := by
  have H := serve_same (h := hostBy O S sis) (h' := fun z u => (simStep S i.1
    ⟨keyOf sis y.1, spread x.1, spread x.2, ShortLived.kept S (spread x.2), spread y.2⟩ z u).via O.hash) (seen (spread x.2) y.2) (fun s => s.1 = (begun S.B i x y).1)
    (fun z s hs => .of_eq (host_seen sis i x y z s hs)) (fun z s hs => hs ▸ host_keeps sis z s) (A i.1) (begun S.B i x y) rfl
  have e : seen (spread x.2) y.2 (begun S.B i x y) = .empty := by
    simp only [seen, begun, Sim.empty]; congr 1; funext k; split_ifs <;> rfl
  rw [serve_via', e] at H
  refine .trans (same_on (fun r hr => .of_eq (h r.1 r.2 hr)) (serve_keeps sis (A i.1) _)) ?_
  rw [Common.via_bind]
  exact .trans (.of_eq (Law.map_bind (fun r : _ × Mem S.cap => (r.1, seen (spread x.2) y.2 r.2)) _ fun r => (f r).via O.hash).symm) (H.left _)
def lastKey (O : Oracles) (out : Bytes × List Sig) (s : Mem S.cap) : Prog O.Q O.R Prop :=
  s.2.2.1.elim (pure False) fun t => winsBy O (.of s.1.1 t.1) s.2.1 s.2.2.2 out
def lastSis (O : Oracles) (out : Bytes × List Sig) (s : Mem S.cap) : Prog O.Q O.R World.Target := foundBy O (.of s.1.1 s.1.2.1) s.2.1 out
def found (a : Rho × Mat) (t : Vec 6 Fq) (r : (Bytes × List Sig) × ShortLived.Sim) : Prg World.Target := do
  let found ← r.1.2.mapM fun sg => do let x ← recompute (look r.2.table) (PK.of a t) r.1.1 sg; pure (x.1, x.2.1, sg.z)
  pure ((found.find? fun x => r.2.table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0))
theorem lastKey_eq (cs hs out) (s : Mem S.cap) : lastKey O out s =
    (winsWith S (look (seen cs hs s).table) s.1.1 out ((seen cs hs s).t.map (·.1)) (seen cs hs s).sessions).via O.hash := by
  obtain ⟨p, T, t, ss⟩ := s
  cases t with
  | none => rfl
  | some t =>
    simp only [lastKey, winsBy, winsWith, points, seen, Option.elim_some, Option.map_some, Common.via_bind, ShortLived.Sets.via_mapM, accepts_over,
      Common.via_map, recompute_hash, digest_hash, Common.via_pure]
    refine bind_congr fun ok => bind_congr fun ws => bind_congr fun mu =>
      congrArg (fun n => (pure ((∀ b ∈ ok, b) ∧ ws.Nodup ∧ n < out.2.length) : Prog O.Q O.R Prop)) ?_
    rw [card_filter, card_filter, sum_range]
    refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    rw [dif_pos k.isLt]
    cases ss k <;> simp
theorem lastSis_eq (cs hs out) (s : Mem S.cap) : lastSis O out s = (found s.1.1 s.1.2.1 (out, seen cs hs s)).via O.hash := by
  simp only [lastSis, foundBy, found, seen, Common.via_bind, ShortLived.Sets.via_mapM, recompute_hash, Common.via_pure, map_eq_pure_bind]
  rfl
end Cost.Short
