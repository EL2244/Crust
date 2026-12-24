import Graupel.Proof.Tamper.Strong.Split
import Graupel.Reshare.Strong.Proof.Front
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing: two signatures at one point solve MSIS, and otherwise the list is packed -/
noncomputable section
namespace Graupel.Reshare.Strong.Front
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg lazy_map via_call Tab)
open Graupel.Out (law_random lazy_side leaves_fixed)
open Graupel.OneMore (High pack unpack)
open Graupel.OneMore.Up (Fine yields_mapM yields_accepts yields_marked pure_out via_marked either)
open Graupel.Release.Marks.Up (sieve spot)
open Graupel.Reshare.Release (Entry)
open Graupel.Reshare.AfterKeygen (Rings dealing)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Table (fromTable lazy_fromTable)
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc pure_then)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q α β : Type} {R : Q → Type} (G : Course F R)
  {hash : Bytes → Prog Q R Out} (n : ℕ) (g : (z : Oracles) → z.Ans)
attribute [local irreducible] rings

/-- The log holds the public key pk, and its notes are those of the outputs. -/
def Keyed (pk : PK) (w : Log (scheme F)) : Prop :=
  w.pub.1.pk = pk ∧ ∀ i r x o k, Event.step (S := scheme F) i r x o k ∈ w.events → k = notes pk o
theorem Keyed.origin {pk} {w : Log (scheme F)} (h : Keyed pk w) {o} (b : w.Born o) : o.key = pk := by
  rcases b with e | ⟨_, -, i, -, run, aux, -, x, y, k, ev, m⟩
  · rw [show o = _ from e, ← h.1]
  · rw [h.2 _ _ _ _ _ ev] at m
    rcases y with y | y <;> cases y <;> simp [notes] at m
    exact m
theorem Keyed.start {C : Finset (Seat L)} {t ek} : Keyed t.pk (⟨(t, ek), C.toList.map .corrupt⟩ : Log (scheme F)) :=
  ⟨rfl, fun _ _ _ _ _ m => by obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩
theorem Keyed.add {pk} {w : Log (scheme F)} (h : Keyed pk w) (i r x o) : Keyed pk (w.add (.step i r x o (notes pk o))) :=
  ⟨h.1, fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; rfl) (h.2 _ _ _ _ _)⟩
variable (hash) in
/-- The run shows the dealer's public key, it answers the hash by the oracle, and it keeps J, which gives the key and the notes. -/
structure Fits (J : PK → G.σ → Prop) : Prop where
  view : ∀ k κ x, (G.start k κ x).1.1.1.pk = κ.table.pk
  first : ∀ k κ x, J κ.table.pk (G.start k κ x).2
  read : ∀ y s, (hash y).serve G.answer s = (·, s) <$> baseOracle (.H y)
  keep : ∀ g pk x s, J pk s → ∀ r ∈ (fixed g (G.answer x s)).support, J pk r.2
  ends : ∀ pk s, J pk s → ∀ e ∈ G.ended s, Keyed pk e.2.1

/-! ## The game at a fixed table -/
theorem dealing_at : dealing L = sample (unif Key) >>= dealingAt L := by
  simp only [dealing, keyGen, then_assoc, pure_then]; rfl
theorem dealt_at (ρ) : ∀ d ∈ (fixed g ((dealingAt L ρ).via baseOracle)).support, d.1.table.pk.A = g (.inl (.expandA ρ)) := fun d m => by
  simp only [dealingAt, Tamper.Strong.keysAt, baseOracle, sample, call, bind, pure, Prog.bind, Prog.via, fixed, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  rfl
/-- The run up to the adversary's output, and the verdict. -/
def played (A : Given F → Prog Q R α) (k : Rings L kem) (d : Keys × (Party → RQ)) : Prog Oracles Oracles.Ans (α × G.σ) :=
  (A (G.start k d.1 d.2).1).serve G.answer (G.start k d.1 d.2).2
def judged (win : Win E L kem α) (r : α × G.σ) : Prog Oracles Oracles.Ans Bool :=
  (fun b : Prop => @decide b (propDecidable _)) <$> (G.ended r.2).elim (pure False) fun e => win e.1 e.2.2 r.1 e.2.1
def whole (A : Given F → Prog Q R α) (last : α × G.σ → Prog Oracles Oracles.Ans Bool) : Prog Oracles Oracles.Ans Bool :=
  closed (rings L kem) >>= fun k => sample (unif Key) >>= fun ρ => (dealingAt L ρ).via baseOracle >>= fun d => played G A k d >>= last
theorem success_eq (win : Win E L kem α) (A : Given F → Prog Q R α) :
    G.success win A = (lazy Oracles.dist (whole G A (judged G win)) (fun _ => none) true).toReal := by
  have e : whole G A (judged G win) = (fun b : Prop => decide b) <$> (closed (rings L kem) >>= fun k => (dealing L).via baseOracle >>= fun y =>
      (A (G.start k y.1 y.2).1).serve G.answer (G.start k y.1 y.2).2 >>= fun r =>
        (G.ended r.2).elim (pure False) fun e => win e.1 e.2.2 r.1 e.2.1) := by
    simp only [whole, played, dealing_at, then_map, Hop.via_bind, via_sample, then_assoc]
    rfl
  rw [e, lazy_map, Core.map_decide, ← law_random]; rfl
theorem fixed_rest (A : Given F → Prog Q R α) (k ρ) (last : α × G.σ → Prog Oracles Oracles.Ans Bool) :
    fixed g ((dealingAt L ρ).via baseOracle >>= fun d => played G A k d >>= last) true =
      avg (fixed g ((dealingAt L ρ).via baseOracle)) fun d => avg (fixed g (played G A k d)) fun r => fixed g (last r) true :=
  (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans (congrArg _ (funext fun _ =>
    (congrArg (· true) (fixed_bind ..)).trans (bind_true ..))))
theorem fixed_whole (A : Given F → Prog Q R α) (last) : fixed g (whole G A last) true = avg (fixed g (closed (rings L kem))) fun k =>
    avg (unif Key) fun ρ => avg (fixed g ((dealingAt L ρ).via baseOracle)) fun d =>
      avg (fixed g (played G A k d)) fun r => fixed g (last r) true :=
  (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans (congrArg _ (funext fun k =>
    (bind_true ..).trans (congrArg _ (funext fun ρ => fixed_rest G g A k ρ last)))))
theorem fixed_passOn {last : α → PK → Prog Q R β} {w : α → PK → β} (h : ∀ s a pk, Yields (fun p : Prog Q R β =>
    fixed g (p.serve G.answer s)) (last a pk) (w a pk)) (A : Given F → Prog Q R α) (k d) :
    fixed g (played G ((passOn F last).run A) k d) =
      (fixed g (played G A k d)).map fun r => (w r.1 (G.start k d.1 d.2).1.1.1.pk, r.2) := by
  rw [played, run_passOn]
  refine (congrArg _ (Law.serve_bind ..)).trans ((fixed_bind ..).trans (congrArg _ (funext fun r => ?_)))
  exact (congrArg (fun p => fixed g (Prog.serve G.answer p r.2)) (bind_pure _).symm).trans (h r.2 r.1 _ pure)
variable {G} in
theorem Fits.yields {J} (h : Fits G hash J) (s y) : Yields (fun p : Prog Q R β => fixed g (p.serve G.answer s)) (hash y) (g (.inl (.H y))) :=
  fun k => (congrArg (fixed g) (Law.serve_bind (hash y) k s)).trans (by rw [h.read]; rfl)

/-! ## The reduction to MSIS -/
def solving (M : Mat) (r : Many L kem.EK × G.σ) : Prog Oracles Oracles.Ans Bool :=
  (fun m => decide (OneMore.Up.Solves M (OneMore.Up.gap m))) <$> marked n (fun y => baseOracle (.H y)) r.1.1.key r.1.2.1 r.1.2.2
def solver (A : Lister F R) : Prog Oracles Oracles.Ans Bool := sample (unif Key) >>= fun ρ =>
  .ask (Sum.inl (Oracle.expandA ρ)) fun M => closed (rings L kem) >>= fun k => (dealingAt L ρ).via baseOracle >>= fun d =>
    played G A k d >>= solving G n M
def cellOf (a : Rho × Mat) : Tab Oracles.Ans :=
  @update _ _ (fun _ _ => propDecidable _) (fun _ => none) (.inl (.expandA a.1)) (some a.2)
theorem planted_eq (a : Rho × Mat) : planted a = fun z => (fromTable (cellOf a) z).via fun z => id <$> call (Sum.inr z) := by
  funext z
  by_cases h : z = .inl (.expandA a.1)
  · subst h; simp only [planted, fromTable, cellOf, update_self, if_true]; rfl
  rw [fromTable, cellOf, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ h]
  rcases z with z | z
  swap; · rfl
  cases z
  case expandA ρ => exact if_neg fun e : ρ = a.1 => h (e ▸ rfl)
  all_goals rfl
theorem msis_body (A : Lister F R) (a : Rho × Mat) : ((G.toMsis n).first a >>= fun y =>
    (A y.1).serve (G.toMsis n).host y.2 >>= fun r => (G.toMsis n).last r.1 r.2) = (closed (rings L kem) >>= fun k =>
      (dealingAt L a.1).via baseOracle >>= fun d => played G A k d >>= fun r => (fun m => (OneMore.Up.gap m, -a.2.app (OneMore.Up.gap m))) <$>
        marked n (fun y => baseOracle (.H y)) r.1.1.key r.1.2.1 r.1.2.2).via (planted a) := by
  have mark (pk m S) : (marked n (fun y => baseOracle (.H y)) pk m S).via (planted a) = marked n (fun y => planted a (.inl (.H y))) pk m S :=
    via_marked n (planted a) _ pk (⟨pk, Graupel.committee 0 0⟩, m, S)
  have deal : ((dealingAt L a.1).via baseOracle).via (planted a) = (dealingAt L a.1).via fun z => planted a (.inl z) :=
    (via_twice ..).trans (congrArg (Prog.via · _) (funext fun _ => via_call ..))
  simp only [played, Hop.via_bind, Hop.via_serve, Hop.via_map, mark, deal, Out.closed_via]
  refine (then_assoc ..).trans (bind_congr fun k => (then_assoc ..).trans (bind_congr fun d => ?_))
  exact (congrArg (· >>= _) (Key.serve_carry (fun a x s => (G.answer x s).via (planted a)) a _ _)).trans (map_then ..)
theorem msis_eq (A : Lister F R) :
    World.rom.msis65 ((G.toMsis n).run A) = (lazy Oracles.dist (solver G n A) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (pure_out ((G.toMsis n).run A (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)).trans ?_
  refine (lazy_map ..).trans ((congrArg (fun p => (lazy _ (aside Oracles.dist p) _).map _) (msis_body G n A (ρ, M))).trans ?_)
  rw [planted_eq, ← via_twice]
  erw [lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Oracles (Bytes ⊕ Oracles) _ Oracles.Ans (Two (fun _ => Out) Oracles.Ans) Oracles.dist
    (laws (fun _ => unif Out) Oracles.dist) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map]
  simp only [Option.or_none, then_map, map_twice]
  rfl

/-! ## The split -/
/-- What the layer packing outputs. -/
def boxed (a : Many L kem.EK) (m : List (Prop × High × Sig)) : Forgery (types L kem.EK) :=
  ⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩
/-- The valid signatures of a winning list, each once, solve MSIS, or their packed list goes beyond the released attempts. -/
theorem packed {g : (z : Oracle) → z.Ans} {l} {w : Log (scheme F)} {a : Many L kem.EK} (h : Off g l w a) (key : a.1.key = w.pub.1.pk) :
    let S := sieve g a.1.key a.2.1 a.2.2; let x := OneMore.Up.marks (fun y => g (.H y)) a.1.key a.2.1 S
    Beyond g l w (boxed (a.1, a.2.1, S) x) ∨ OneMore.Up.Solves a.1.key.A (OneMore.Up.gap x) := by
  intro S x
  have mem {s} : s ∈ S ↔ s ∈ a.2.2 ∧ Fine (fun y => g (.H y)) a.1.key a.2.1 s := by
    simp only [S, sieve, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  have nd : S.Nodup := List.nodup_dedup _
  have fine s (m : s ∈ S) := (mem.1 m).2
  refine (either (pk := a.1.key) (a := (⟨a.1.key, Graupel.committee 0 0⟩, a.2.1, S)) fine nd).imp_left fun e => ⟨h.1, by simp [boxed, weight], ?_⟩
  have some : S ≠ [] := fun u => h.2.elim (fun ⟨s, m, v, _⟩ => by simpa [u] using mem.2 ⟨m, v⟩)
    fun ⟨s, m, _, _, v, _⟩ => by simpa [u] using mem.2 ⟨m, v⟩
  simp only [OneMore.Up.boxed, boxed] at e ⊢
  split_ifs at e ⊢ with c
  swap; · exact (some (List.eq_nil_of_length_eq_zero (e.symm.trans (by simp [unpack])))).elim
  obtain ⟨s, hs, ok, new⟩ := h.2.resolve_right fun ⟨s, m, s', m', v, v', ne, same⟩ => by
    have := c.2
    simp only [x, OneMore.Up.marks, List.map_map] at this
    exact ne ((List.nodup_map_iff_inj_on nd).1 this s (mem.2 ⟨m, v⟩) s' (mem.2 ⟨m', v'⟩)
      (Games.encodings.2.1 (List.append_cancel_left same)))
  refine ⟨(highOf (fun y => g (.H y)) a.1.key s, s), ?_, key ▸ new⟩
  rw [OneMore.unpacks _ fun e he => ?_]
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem (mem.2 ⟨hs, ok⟩), rfl⟩
  · obtain ⟨_, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    exact (congrArg List.length (fine y hy).1.2).trans (length_take48 _)
variable {G} in
theorem split_le {J} (h : Fits G hash J) (A : Lister F R) (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) :
    G.success pointGoal A ≤ World.rom.msis65 (((sifting F n hash).comp (G.toMsis n)).run A) +
      G.success beyond (((sifting F n hash).comp (packing F n hash)).run A) := by
  rw [composes, composes, success_eq, success_eq, msis_eq, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracles.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  let g' (z : Oracle) : z.Ans := g (.inl z)
  have sift (k d) := fixed_passOn G g (w := fun (a : Many L kem.EK) pk => ((a.1, a.2.1, sieve g' pk a.2.1 (a.2.2.take n)) : Many L kem.EK))
    (fun s a pk => by
      have := (yields_mapM (fun x => (yields_accepts (h.yields (β := Many L kem.EK) g s) pk a.2.1 x).map (·, x)) (a.2.2.take n)).map
        fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many L kem.EK)
      simpa only [sieve, List.filter_map, List.map_map, comp_def, List.map_id'] using this) A k d
  have pack (k d) := fixed_passOn G g (fun s a pk => (yields_marked (h.yields g s) n pk (⟨pk, Graupel.committee 0 0⟩, a.2)).map (boxed a))
    ((sifting F n hash).run A) k d
  have solve : fixed g (solver G n ((sifting F n hash).run A)) true = avg (fixed g (closed (rings L kem))) fun k =>
      avg (unif Key) fun ρ => avg (fixed g ((dealingAt L ρ).via baseOracle)) fun d =>
        avg (fixed g (played G ((sifting F n hash).run A) k d)) fun r => fixed g (solving G n (g (.inl (.expandA ρ))) r) true := by
    refine (bind_true ..).trans (Eq.trans (congrArg _ (funext fun ρ => ?_)) (Hyb.avg_comm ..))
    show fixed g (closed (rings L kem) >>= fun k => (dealingAt L ρ).via baseOracle >>= fun d =>
      played G ((sifting F n hash).run A) k d >>= solving G n (g (.inl (.expandA ρ)))) true = _
    rw [fixed_bind, bind_true]
    exact congrArg _ (funext fun k => fixed_rest G g _ k ρ _)
  rw [one_mul, add_zero, fixed_whole, fixed_whole, solve, ← Hyb.avg_add]
  refine avg_le_avg fun k _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  erw [pack, sift, avg_map, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨len, kept⟩ := Key.serve_keeps g (J := J d.1.table.pk) (h.keep g _) (short _) _ (h.first ..) r hr
  have three (a) : fixed g (solving G n (g (.inl (.expandA ρ))) (a, r.2)) = _ := ((yields_marked (δ := Bool) (ev := fixed g)
    (v := fun y => g' (.H y)) (hash := fun y => baseOracle (.H y)) (fun _ _ => rfl) n a.1.key (⟨a.1.key, Graupel.committee 0 0⟩, a.2)).map _).fixed
  rcases e : G.ended r.2 with _ | ⟨F', w, l⟩
  · refine le_of_eq_of_le ?_ zero_le
    simp only [judged, e, Option.elim]
    exact (congrArg (PMF.pure · true) (@decide_eq_false _ (propDecidable _) id)).trans (PMF.pure_apply_of_ne _ _ (by decide))
  have keyed : Keyed d.1.table.pk w := h.ends _ _ kept _ e
  have one : fixed g (judged G pointGoal r) = .pure (@decide (Off g' l w r.1) (propDecidable _)) := by
    simp only [judged, e, Option.elim]
    exact (fixed_map ..).trans ((congrArg _ (fixed_pointGoal ..)).trans (PMF.pure_map ..))
  have two (f) : fixed g (judged G beyond (f, r.2)) = .pure (@decide (Beyond g' l w f) (propDecidable _)) := by
    simp only [judged, e, Option.elim]
    exact (fixed_map ..).trans ((congrArg _ (fixed_beyond ..)).trans (PMF.pure_map ..))
  refine (congrArg (· true) one).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· true + · true) (two _) (three _)).symm)
  by_cases yes : Off g' l w r.1
  swap; · exact le_of_eq_of_le ((congrArg (PMF.pure · true) (@decide_eq_false _ (propDecidable _) yes)).trans
      (PMF.pure_apply_of_ne _ _ (by decide))) zero_le
  have key : r.1.1.key = d.1.table.pk := keyed.origin yes.1.1
  have few : (sieve g' r.1.1.key r.1.2.1 r.1.2.2).length ≤ n :=
    (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans len)
  have view : (G.start k d.1 d.2).1.1.1.pk = r.1.1.key := (h.view ..).trans key.symm
  refine (PMF.coe_le_one ..).trans ((packed yes (key.trans keyed.1.symm)).elim (fun e => le_add_right ?_) fun e => le_add_left ?_) <;>
    refine ((congrArg (PMF.pure · true) (@decide_eq_true _ (propDecidable _) ?_)).trans (PMF.pure_apply_self _)).ge <;>
    dsimp only <;> rw [view, List.take_of_length_le len, List.take_of_length_le few]
  · exact e
  · exact (congrArg PK.A key).trans (dealt_at g ρ d hd) ▸ e

/-! ## The three runs -/
variable (F) in
/-- The log is keyed, and each machine holds a table with the key pk. -/
def Kept (pk : PK) (c : Config (scheme F)) : Prop := Keyed pk c.log ∧ ∀ s, (Core.table (c.state s).1).pk = pk
theorem Kept.answer {pk} {c : Config (scheme F)} (h : Kept F pk c) (x) : Leaves (fun r => Kept F pk r.2) ((model F).answer x c) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro u
    let P (y : ((scheme F).Out × List (Note (types L kem.EK))) × (scheme F).State) := y.1.2 = notes pk y.1.1 ∧ (Core.table y.2.1).pk = pk
    refine leaves_bind (P := fun r : (_ × (scheme F).State) × _ => P r.1) (Key.leaves_served _ (Text.leaves_via (Text.leaves_then
      (Key.leaves_served _ (Out.step_kept (c.state i).1 run x) _) fun y k => ?_) _) _) ?_
    · exact ⟨congrArg (notes · _) (h.2 i), (congrArg Table.pk k.table).trans (h.2 i)⟩
    rintro ⟨⟨⟨o, k⟩, s⟩, z⟩ ⟨u, e⟩
    obtain rfl : k = notes pk o := u
    refine ⟨h.1.add .., fun j => ?_⟩
    by_cases a : j = i
    · subst a; exact (congrArg (fun y : (scheme F).State => y.1.table.pk) (dif_pos rfl)).trans e
    · exact (congrArg (fun y : (scheme F).State => y.1.table.pk) (dif_neg a)).trans (h.2 j)
variable (F) (C : Finset (Seat L))
theorem fits_dealt : Fits (Dealt.course F C (Dealt.onCiphertexts F)) (Dealt.hash F) fun pk s => Kept F pk s.2.1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨.start, fun _ => rfl⟩, fun _ _ => rfl,
    fun g _ x _ h => leaves_fixed g (Text.leaves_then (h.answer x) fun _ => id), fun _ _ h _ m => by cases m; exact h.1⟩
theorem draw_pk {c : IdealKeygen.Choice} {κ κ' : Keys} (m : κ' ∈ (c.draw κ).support) : κ'.table.pk = κ.table.pk := by
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  rfl
/-- Each phase holds the key pk. -/
def Phased (pk : PK) : AfterKeygen.Phase F → Prop
  | .dealt κ | .drawn κ => κ.table.pk = pk
  | .running _ _ c .. => Kept F pk c
theorem fits_generated (test) : Fits (Generated.course F C test) (Generated.hash F) fun pk s => Phased F pk s.2 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun y ⟨_, s⟩ => by cases s <;> rfl, fun g pk x ⟨k, s⟩ h r m => ?_, fun pk ⟨_, s⟩ h e m => ?_⟩
  swap
  · cases s <;> simp only [Generated.course, Option.mem_def] at m
    iterate 2 cases m
    split_ifs at m; cases m; exact h.1
  obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ m)
  have same {β : Type} (p : Prog Oracles Oracles.Ans β) : Leaves (fun r => Phased F pk r.2) ((·, s) <$> p) := leaves_map _ fun _ => h
  rcases x with (x | d) | c <;> cases s
  · exact leaves_fixed g (same _) y u
  · exact leaves_fixed g (same _) y u
  · exact leaves_fixed g (P := fun r : _ × AfterKeygen.Phase F => Phased F pk r.2) (Text.leaves_then (Kept.answer h x) fun _ => id) y u
  · exact leaves_fixed g (same (pure ())) y u
  · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨h ▸ .start, fun _ => h⟩
  · exact leaves_fixed g (same (pure ())) y u
  · obtain ⟨κ', v, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    cases (PMF.mem_support_pure_iff ..).1 u
    exact (draw_pk v).trans h
  all_goals exact leaves_fixed g (same (pure none)) y u
variable {F} in
/-- The players keep their log keyed. -/
theorem players_keyed {pk} {p : Players F} (h : Keyed pk p.log) (x) :
    Leaves (fun r => Keyed pk r.2.log) ((players F C fun _ _ => pure ()).host x p) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  · obtain rfl := h.1
    dsimp only [players]
    split_ifs
    exacts [leaves_map _ fun _ => h.add .., h]
  · exact h
  · exact x.elim
section
variable {Z Z' σ γ δ : Type} {V : Z → Type} {V' : Z' → Type}
/-- P holds at the end of each path whose draws lie in their supports. -/
def Ends (P : γ → Prop) : Prog Z V γ → Prop
  | .ret a => P a | .draw q k => ∀ b ∈ q.support, Ends P (k b) | .ask _ k => ∀ r, Ends P (k r)
variable {P : γ → Prop} {P' : δ → Prop} {p : Prog Z V γ}
theorem Ends.of (h : Leaves P p) : Ends P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.bind (h : Ends P p) {f : γ → Prog Z V δ} (u : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.map (h : Ends P p) {f : γ → δ} (u : ∀ a, P a → P' (f a)) : Ends P' (f <$> p) := h.bind u
theorem Ends.serve (h : Ends P p) (H : (x : Z) → σ → Prog Z' V' (V x × σ)) (s) : Ends (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m) s
  | ask x k ih => exact (Ends.of (leaves_true (H x s))).bind fun r _ => ih r.1 (h r.1) r.2
theorem Ends.support (h : Ends P p) (g : (z : Z) → V z) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro b m; obtain ⟨c, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c u) b m
  | ask x k ih => exact ih _ (h _)
end
variable {F} in
/-- The keys beside the players hold pk, and from the change on the log is keyed. -/
def Seats (pk : PK) (s : Option Bool × Σ g, AfterKeygen.Seated F g) : Prop :=
  s.2.2.1.2.1.table.pk = pk ∧ (s.1.isSome → Keyed pk s.2.2.2.1.log)
attribute [local irreducible] dealing Tamper.Short in
theorem playing_seats {fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Entry L) → Prog Oracles Oracles.Ans Bool}
    (test pk x) (s : (AfterKeygen.playing F C fin false test).σ) (h : Seats pk s.2) :
    Ends (fun r => Seats pk r.2.2) ((AfterKeygen.playing F C fin false test).host x s) := by
  obtain ⟨u, b, n, y, p, l⟩ := s
  rcases x with (x | d) | c
  · simp only [AfterKeygen.playing, IdealKeygen.drawn, Tamper.late]
    split_ifs with _ live
    any_goals exact h
    have one (x) (v : b.isSome) := Text.leaves_then (P' := fun r : _ × AfterKeygen.Seated F n => Seats pk (b, ⟨n, r.2⟩))
      (f := fun r => (r.1, y, r.2, AfterKeygen.entries (F.naming n) test y.2.1 p.core x r.1 ++ l)) (players_keyed C (h.2 v) x)
      fun _ k => ⟨h.1, fun _ => k⟩
    refine Ends.map (P := fun r : _ × Option Bool × Σ g, AfterKeygen.Seated F g => Seats pk r.2)
      (Ends.map (P := fun r : _ × Σ g, AfterKeygen.Seated F g => Seats pk (b, r.2)) (.of ?_) fun _ k => k) fun _ k => k
    refine Text.leaves_via ?_ _
    refine Text.leaves_then (P := fun r : _ × AfterKeygen.Seated F n => Seats pk (b, ⟨n, r.2⟩)) ?_ ?_
    swap; · exact fun _ k => k
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    exacts [fun _ => h, one (.step i r x) (live.resolve_right nofun), h, x.elim]
  · simp only [AfterKeygen.playing, IdealKeygen.drawn, Tamper.late]
    split_ifs
    any_goals exact h
    exact fun _ => ⟨h.1, fun _ => h.1 ▸ .start⟩
  · cases u
    exacts [h, fun κ m => ⟨(draw_pk m).trans h.1, h.2⟩]
theorem keep_linked (test) (g pk x) (s : (Generated.linked F C test).σ) (h : Seats pk s.1.1.1.2) :
    ∀ r ∈ (fixed g ((Generated.linked F C test).answer x s)).support, Seats pk r.2.1.1.1.2 := by
  have comp {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (A : Common.Layer I R α I' R' α')
      (B : Common.Layer I' R' α' I'' R'' α'') (J : A.σ → Prop) (x) (s : A.σ × B.σ) (h : Ends (fun r => J r.2) (A.host x s.1)) :
      Ends (fun r => J r.2.1) ((A.comp B).host x s) :=
    Ends.map (P := fun r : (_ × A.σ) × B.σ => J r.1.2) (h.serve _ _) fun _ k => k
  have a := comp (AfterKeygen.playing F C (fun g => verdict (F.naming g) (Apart (F.naming g))) false test) (AfterKeygen.picking F C Bool)
    (Seats pk ·.2) x s.1.1 (playing_seats F C test pk x s.1.1.1 h)
  have b := comp (Generated.toStores F C test) (toPrf F C 6) (Seats pk ·.1.2) x s.1 a
  refine Ends.support (P := fun r : _ × (Generated.linked F C test).σ => Seats pk r.2.1.1.1.2) ?_ g
  exact Ends.map (b.serve Generated.functions s.2) fun _ k => k
theorem fits_linked (test) : Fits (Generated.linked F C test) (Generated.hash F) fun pk s => Seats pk s.1.1.1.2 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, nofun⟩, fun y ⟨⟨⟨⟨u, b, _⟩, _⟩, _⟩, _⟩ => by cases u <;> cases b <;> rfl,
    keep_linked F C test, fun pk ⟨⟨⟨⟨u, b, n, y, p, l⟩, K⟩, v⟩, U⟩ h e m => ?_⟩
  simp only [Generated.linked, Option.mem_def] at m
  split_ifs at m with c; cases m; exact h.2 (by rw [c.1]; rfl)
end Graupel.Reshare.Strong.Front
namespace Graupel.Reshare.Strong
theorem Dealt.split : Dealt.Split := fun _ _ _ F C n A => Front.split_le n (Front.fits_dealt F C) A
theorem Generated.split : Generated.Split := fun _ _ _ F C n A => Front.split_le n (Front.fits_generated F C _) A
theorem Generated.idealSplit : Generated.IdealSplit := fun _ _ _ F C n A => Front.split_le n (Front.fits_linked F C _) A
end Graupel.Reshare.Strong
