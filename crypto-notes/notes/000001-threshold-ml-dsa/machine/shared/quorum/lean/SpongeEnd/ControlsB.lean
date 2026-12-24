import SpongeEnd.Reads
import SpongeEnd.EndC
import SpongeEnd.Light
import Sponge.Real
import SpongeJoin.Law
import SpongeProg.Top
import MoulinBinary.End
/-! Controls of the tables, of the games on ML-KEM and of the place of the hook. No theorem uses them. -/
namespace Threshold.Moulin.Perm.Control
open Skel Skel.Dist E2E E2E.RO E2E.AK Classical
open Lang (Oracle)

theorem flat_nodup {α β : Type} {l : List α} {f : α → List β} (n : l.Nodup) (h : ∀ a, (f a).Nodup) (g : β → α) (k : ∀ a, ∀ x ∈ f a, g x = a) :
    (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨fun a _ => h a, n.imp fun c x hx y hy (e : x = y) => c ((k _ x hx).symm.trans (e ▸ k _ y hy))⟩
theorem strings_nodup : ∀ n, (strings n).Nodup
  | 0 => List.pairwise_singleton ..
  | n + 1 => flat_nodup List.nodup_range (fun _ => List.Pairwise.map _ (fun _ _ c e => c (List.tail_eq_of_cons_eq e)) (strings_nodup n))
    (·.headD 0) fun _ _ m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
theorem strings_len : ∀ {n x}, x ∈ strings n → x.length = n
  | 0, _, h => List.mem_singleton.1 h ▸ rfl
  | n + 1, _, h => by
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 h
    obtain ⟨_, a, rfl⟩ := List.mem_map.1 m
    exact congrArg (· + 1) (strings_len a)
/-- No point stands twice, and the law of the tables has mass 1. -/
theorem tables_ok : points.Nodup ∧ tables.mass = 1 := by
  refine ⟨flat_nodup (by decide) (fun d => flat_nodup List.nodup_range (fun n => flat_nodup (strings_nodup n)
    (fun x => List.Pairwise.map _ (fun _ _ c e => c (congrArg (·.2.2) e)) List.nodup_range) (·.2.1) fun _ _ m => ?_) (·.2.1.length) fun _ _ m => ?_) (·.1)
    fun _ _ m => ?_, Ora.tables_mass⟩
  all_goals simp only [List.mem_flatMap, List.mem_map] at m
  · obtain ⟨_, -, rfl⟩ := m; rfl
  · obtain ⟨_, a, _, -, rfl⟩ := m; exact strings_len a
  · obtain ⟨_, -, _, -, _, -, rfl⟩ := m; rfl
attribute [local irreducible] tables unifT

/-- A constant has no advantage. -/
theorem constant (k r b) : advKemAt k r (fun _ => .ret b) = 0 := by
  refine (E_congr _ (g := fun _ => 0) fun O => ?_).trans (by rw [E_const, Rat.mul_zero])
  simp only [Prog.out, kemSys, Prog.run, Pr, E_map, E_bind, E_pure, Rat.sub_self]
section
variable {K : Kem1} (p : Party)
/-- Opens the key of p, then names the key of a later ciphertext. -/
def opens : Prog (OQ K) (OA K) Unit := .ask (.corruption p []) fun _ => .ask (.enc p) fun
  | .ct _ c (some e) => .ask (.test c (bytesOf e.k)) fun _ => .ret ()
  | _ => .ret ()
theorem opens_eq : advOpen K 1 1 (opens p) = rate K.toKem := by
  simp only [advOpen, opens, rate, Pr, Prog.run, kemO, withKey, E_bind, E_pure, Nat.reduceLeDiff, if_false, E2E.upd, if_true, K.enc_eq, E_map]
  refine E_congr _ fun x => E_congr _ fun m => ?_
  by_cases c : K.dec x.2 (K.encI x.1 m).1 = (K.encI x.1 m).2 <;> simp [c, Prog.run]
/-- Names all keys of l. -/
def names (c : K.CT) : List AK.Ky → Prog (OQ K) (OA K) Unit
  | [] => .ret ()
  | v :: l => .ask (.test c (bytesOf v)) fun _ => names c l
theorem names_wins (c : K.CT) (l : List AK.Ky) : ∀ s : OSt K, (s.won = true ∨ ∃ e ∈ s.shut, e.ct = c ∧ e.k ∈ l) →
    (((names c l).run (Cca.ko K 1 1) s).E fun r => ind r.2.won) = 1 := by
  induction l with
  | nil => intro s h; simp only [names, Prog.run, E_pure, h.resolve_right nofun, ind_true]
  | cons v l ih =>
    intro s h
    simp only [names, Prog.run, Cca.ko, kemO, E_bind, E_pure]
    split
    · exact ih _ (.inl rfl)
    · next n => exact ih _ (h.imp_right fun ⟨e, a, b, d⟩ => ⟨e, a, b, (List.mem_cons.1 d).resolve_left fun z => n ⟨e, a, b, z ▸ rfl⟩⟩)
noncomputable def tries : Prog (OQ K) (OA K) Unit := .ask (.enc p) fun | .ct _ c _ => names c (MM.univ _) | _ => .ret ()
attribute [local irreducible] names in
theorem tries_eq (h : K.gen.mass = 1) : advOpen K 1 1 (tries p) = 1 := by
  show ((Prog.run (Cca.ko K 1 1) (tries p) {}).E fun r => ind r.2.won) = 1
  rw [tries, Prog.run, E_bind]
  generalize e : (fun r : OA K × OSt K => Dist.E _ _) = g
  simp only [Cca.ko, kemO, withKey, E_bind, Nat.reduceLeDiff, if_false, E_map]
  rw [E_congr _ (g := fun _ => 1), E_const, h, Rat.one_mul]
  intro x
  rw [E_congr _ (g := fun _ => 1), E_const, @PF.unifT_mass _ _ ⟨fun _ => 0⟩, Rat.one_mul]
  intro m
  subst e
  split
  · simp only [Prog.run, E_pure, ind_true]
  · exact names_wins _ _ _ (.inr ⟨_, List.mem_cons_self, rfl, MM.mem_univ _⟩)
end
theorem gen_mass (O) : (mlkemAt O).gen.mass = 1 := (PF.mass_map (Orc.octets 64) _).trans (Orc.octets_mass 64)
/-- After an opening only a failure wins; a test of each key wins. -/
theorem openings (p) : advOpenAt 1 1 (fun _ => opens p) = fails ∧ advOpenAt 1 1 (fun _ => tries p) = 1 :=
  ⟨E_congr _ fun _ => opens_eq p, (E_congr _ (g := fun _ => 1) fun O => tries_eq p (gen_mass O)).trans
    (by rw [E_const, Ora.tables_mass, Rat.one_mul])⟩

/-- Runs against a system are among the values. -/
theorem worth_run {Q A α σ : Type} (st : Step σ Q A) (t : α × σ → Rat) (T : Prog Q A α) :
    worth (fun x s => t (x, s)) (fun q v s => (st s q).E fun r => v r.1 r.2) T = fun s => (T.run st s).E t := by
  induction T with
  | ret x => simp only [worth, Prog.run, E_pure]
  | ask q k ih => simp only [worth, Prog.run, E_bind, ih]
  | coin d k ih => simp only [worth, Prog.run, E_bind, ih]
theorem unread {Q A α : Type} {Q' A' : Oracle → Type} (f : ∀ O, Q → Q' O) (g : ∀ O, A' O → A) (O O' : Oracle) (r : α → Unit → Rat)
    (a : ∀ O, Q' O → Rat) (e : ∀ q, a O (f O q) = a O' (f O' q)) {P : Prog (Q ⊕ XQ) (A ⊕ Y) α} (h : P.Budget (Sum.elim (fun _ => 0) fun _ => 1) 0) :
    worth r (fun q _ _ => a O q) (feed O (f O) (g O) P) () = worth r (fun q _ _ => a O' q) (feed O' (f O') (g O') P) () := by
  induction P with
  | ret x => rfl
  | coin d k ih => exact E_congr_supp fun b hb => ih b (h b hb)
  | ask q k ih =>
    cases q with
    | inl q => exact e q
    | inr q => exact absurd h.1 (Nat.not_succ_le_zero 0)
/-- A bit of the tables takes one read, also in a query after which the run fails. -/
theorem one_read (x : XQ) : Reads toQ ofA 1 (fun O => .ret (O x 0 == 0)) ∧ ¬ Reads toQ ofA 0 (fun O => .ret (O x 0 == 0)) ∧
    ¬ Reads (α := Unit) toO ofO 0 fun O => .ask (.test (@id Bytes []) [(O x 0).val]) fun _ => Prog.fail := by
  refine ⟨⟨.ask (.inr x) fun | .inr y => .ret (y 0 == 0) | _ => .ret false, ⟨Nat.le_refl 1, fun a => by cases a <;> trivial⟩, fun _ _ _ _ => rfl⟩,
    fun ⟨P, a, b⟩ => ?_, fun ⟨P, a, b⟩ => ?_⟩
  · have e := unread toQ ofA (fun _ _ => 0) (fun _ _ => 1) (fun y _ => ind y) (fun _ _ => 0) (fun _ => rfl) a
    rw [b, b] at e
    exact absurd (show ind true = ind false from e) (by decide)
  · have e := unread toO ofO (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ => fun | .test _ v => v.sum | _ => 0) (fun q => by cases q <;> rfl) a
    rw [b, b] at e
    exact absurd (show ((0 : Nat) : Rat) = (1 : Nat) from e) (by decide)

open Lang Processor Sponge
theorem fault_settle : ∀ (l : Events) (s : Store), Ev.fault ∈ l → Ev.fault ∈ settle s l := by
  intro l s h
  fun_induction settle s l <;> simp_all
  grind
theorem fault_replace (G) (l : Events) (h : Ev.fault ∈ replace G l) : Ev.fault ∈ l := by
  fun_induction replace G l <;> simp_all
  grind
/-- A run without fault does not leave the binary for a place beyond it. -/
theorem beyond {c : Processor.Call} {k : Nat} (hc : c.ideal = false) (hk : c.I.bytes.length < k) (π) (O : Oracle) {s}
    (h : Ev.fault ∉ c.events O s) : c.runOn k π s = c.events O s := by
  have all : ∀ {s u}, c.Ends (c.move O) s u → Ev.fault ∉ u → c.Ends (c.moveOn k π) s u := fun r => by
    induction r with
    | back a => exact fun _ => .back a
    | stuck => exact fun n => absurd List.mem_cons_self n
    | @step s t l _ a b _ ih =>
      refine fun n => .step a (.trans ?_ b) (ih fun m => n (List.mem_append_right _ m))
      unfold Call.move Call.moveOn at *
      revert b
      cases (c.P.caller.drop 1).idxOf? s.rip.toNat with
      | some j => exact fun _ => rfl
      | none =>
        have e : c.step s ≠ none → s.rip.toNat ≠ c.P.code + k := fun z y => z (by
          unfold Call.step Machine.Target.step
          rcases (c.T.fetch s.mem).code s.rip with _ | ⟨i, n⟩
          · rfl
          · rcases Isa.stepM c.T.fetch Machine.observer (c.junk s).reg s with _ | ⟨t, e⟩
            · rfl
            · simp [-BitVec.toNat_sub, inside, _root_.guard, show ¬ s.rip.toNat + (n - s.rip).toNat ≤ c.P.code + c.I.bytes.length by omega, failure])
        cases c.I.hooks.lookup (s.rip.toNat - c.P.code) <;> simp only [hc, Bool.false_eq_true, false_and, if_false] <;>
          exact fun b => if_neg (e (by rw [b]; nofun))
  exact (all (Call.ends_result h) h).result
theorem runOn_ideal (c : Processor.Call) (b : Bool) (k π s) : Call.runOn { c with ideal := b } k π s = c.runOn k π s := by
  have e : ∀ (c : Processor.Call) b {m s u}, c.Ends m s u → Call.Ends { c with ideal := b } m s u := fun c b _ _ _ r => by
    induction r with
    | back a => exact .back (c := { c with ideal := b }) a
    | stuck a x => exact .stuck a x
    | step a x _ ih => exact .step a x ih
  by_cases h : ∃ u, c.Ends (c.moveOn k π) s u
  · obtain ⟨u, r⟩ := h
    exact (e c b r).result.trans r.result.symm
  · exact (Call.result_never fun ⟨u, r⟩ => h ⟨u, e { c with ideal := b } c.ideal r⟩).trans (Call.result_never h).symm
theorem fault_marks {t : Events} : Ev.fault ∈ noLeak t ↔ Ev.fault ∈ t := List.mem_filter.trans (and_iff_left rfl)
theorem clean {t : Events} {a b c d} (h : noLeak t = [.reveal a, .reveal b, .reply c d]) : Ev.fault ∉ t := fun m => by
  have := fault_marks.2 m
  simp [h] at this
/-- Functions that hold the pair of cSHAKE256. -/
def flat (b : Fin 256) (x : Sponge.St) : Sponge.St := if x 0 = 0 then fun _ => b else keccakF firstBlock
theorem flat_first (b : Fin 256) : flat b firstBlock = keccakF firstBlock := by
  have : firstBlock 0 ≠ 0 := by rw [firstBlock, Keccak.cshakePrefix_eq]; decide +kernel
  rw [flat, if_neg this]
theorem flat_ne : Kem.Ora.rho (Five.sponge (flat 0)) ((List.replicate 128 0).take 64) ≠ Kem.Ora.rho (Five.sponge (flat 1)) ((List.replicate 128 0).take 64) := by
  rw [Five.sponge_blocks, Five.sponge_blocks]
  exact fun e => absurd (congrArg (·.headD 0) e) (by decide +kernel)
attribute [local irreducible] JCode.entry moulin trace Call.runOn Call.events settle in
/-- With the hook beyond the binary, the link fails. -/
theorem wrong_place (i : Bool) {k : Nat} (hk : (moulin JCode.entry i).I.bytes.length < k) (F) :
    ¬ InPlaceOn k (moulin JCode.entry i) JCode.entry (· = .make) F := fun h => by
  obtain ⟨⟨G, a⟩, -, ⟨H, b⟩, -⟩ := On.carried i
  have o : Octs 128 (.replicate 128 0) := ⟨rfl, by decide +kernel⟩
  have z : ∀ v ∈ [[], [], [], [], [], List.replicate 128 0], v.length ≤ 2 ^ 32 ∧ ∀ x ∈ v, x < 256 := by decide +kernel
  have r := b .make _ z (JPf.entry_fits ..)
  have n := clean (JPf.refines.make keccakOracle _ o)
  obtain ⟨a1, a2⟩ := a .make _ _ _ _ keccakOracle r fun _ => rfl
  have q := fun π => (runOn_ideal (H.call (moulin JCode.entry i) JCode.entry .make [[], [], [], [], [], .replicate 128 0]) false k π _).symm.trans <|
    beyond rfl hk π keccakOracle fun m => n (fault_marks.1 (Eq.mp (congrArg (Ev.fault ∈ ·) (a1 n).1)
      (fault_marks.2 (fault_replace G _ (Eq.mp (congrArg (Ev.fault ∈ ·) (a2 n).1) (fault_settle _ _ m))))))
  have one := fun y => @Ora.Refines.make (Ora.kit (Five.sponge (flat y))) _ _ _ (Ora.refines _).choose_spec _ _ (fun _ _ => rfl) o
  have two := fun y => (h (flat y) (flat_first y) .make _ _ _ _ r (fun _ => rfl) (clean (one y)) (few _ _ _ z)).1.trans (one y)
  have e := Ev.reveal.inj (List.head_eq_of_cons_eq
    ((two 0).symm.trans ((congrArg (fun l => noLeak (settle _ l)) ((q _).trans (q _).symm)).trans (two 1))))
  simp only [Ora.keyGen, Kem.Ora.ek_rho] at e
  exact flat_ne e
end Threshold.Moulin.Perm.Control
