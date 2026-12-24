import ExactSeeds.Robust.Proof.Join.RelabelGood
import ExactSeeds.SlotBatch.Proof.Joined.RelabelCore
import ExactSeeds.Robust.Proof.Join.Plan
/-! # Hidden masks and blinds under last digests in place of names -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup Engine
open Shares (Rg)
open SlotBatch.Joined.Proof.Label
open scoped ENNReal
namespace Label

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
variable {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {streams streams' : J.State → G.H → G.Streams} {st : J.State}

/-- Two lists of streams agree on words, and on masks and blinds under the labels of batches on which the party is ready. -/
structure Close (books : List J.Book) (t t' : G.Streams) : Prop where
  word : t.word = t'.word
  tally : t.tally = t'.tally
  mask : ∀ x, Has books x → t.mask x = t'.mask x
  blind : ∀ x, Has books x → ∀ i, t.blind (x, i) = t'.blind (x, i)
theorem Close.same {books : List J.Book} {t t' : G.Streams} (c : Close books t t') {u : G.Sight} (o : Tagged (Has books) u) (w l) :
    Same u (store w t l) (store w t' l) :=
  ⟨rfl, by simp only [store, c.word], by simp only [store, c.tally], fun b i => by simp only [store, c.mask _ (o b i)],
    fun b i n => by simp only [store, c.blind _ (o b i)]⟩
/-- Such streams give the same acts. -/
theorem host_congr {f : J.E.Func} (c : Good st f) (n : ∀ i, Close (st.party i).books (streams st i) (streams' st i))
    (x : J.Calls) (u : Usual x) : Setup.host H a s hid streams x st = Setup.host H a s hid streams' x st := by
  have act {i x} (p : Plain (Has (st.party i).books) (mem (st.party i).books (st.party i).notes) i x) :
      acts H a s streams st i x = acts H a s streams' st i x := by
    have e : Alike (Has (st.party i).books) (image a.2 s) (side H a s streams st i) (side H a s streams' st i) :=
      ⟨rfl, rfl, rfl, fun _ _ u _ _ o => by simp only [side, State.store, ((n i).same o _ _).message],
        fun _ _ u _ _ o k => by simp only [side, State.store, ((n i).same o _ _).entry k]⟩
    unfold acts
    dsimp only
    rw [front_congr _ _ _ (a, image a.2 s) e (c.fine i).tags p]
  have opt {β : Type} (o : Option β) {k k' : β → J.Code (J.Answer × J.State)} (e : ∀ b, o = some b → k b = k' b) :
      o.elim (pure (.refused, st)) k = o.elim (pure (.refused, st)) k' := by
    cases o
    exacts [rfl, e _ rfl]
  rcases x with (z | z | z) | x
  iterate 3 rfl
  cases x with
  | run i r => exact opt _ fun x e => if_congr Iff.rfl (act (x := .start i x r.lays) ⟨rfl, own_found e⟩) rfl
  | audit i l => exact opt _ fun x _ => act (x := .audit i x) rfl
  | closeAttempt i x => exact opt _ fun x _ => act (x := .plain (.closeAttempt i x)) trivial
  | drop i k x => exact opt _ fun x _ => act (x := .plain (.drop i k x)) trivial
  | approve i m => exact act (x := .plain (.approve i m)) trivial
  | reply i au n e root list => exact act (x := .reply i au n e root list) rfl
  | closeRun i n => exact act (x := .plain (.closeRun i n)) rfl
  | restart i => exact act (x := .plain (.restart i)) rfl
  | account => exact u.elim
  | _ => rfl
theorem quiet_congr {f : J.E.Func} {q : Quiet J} (c : Good q.st f) (n : ∀ i, Close (q.st.party i).books (streams q.st i) (streams' q.st i))
    (x : J.Calls) : quiet H a s streams x q = quiet H a s streams' x q := by
  rcases x with z | x
  · simp only [quiet, host_congr c n (.inl z) trivial]
  cases x
  case account | answer => rfl
  all_goals
    simp only [quiet]
    rw [host_congr c n _ (by trivial)]

variable (G) in
/-- The masks and blinds of `C⁺` under one label of a batch. -/
abbrev Cell := (ZMod (2 ^ 16) → G.One) × (ZMod (2 ^ 16) × Fin 4 → (c : Rg) → Option G.Sl → G.K c)
instance : Fintype (Cell G) := inferInstance
/-- The streams `t` with the masks and blinds of `C⁺` from `M`. -/
def patch (t : G.Streams) (M : G.Dg → Cell G) : G.Streams :=
  { t with
    mask := fun x U => if U = G.plus then (M x.1).1 x.2 else t.mask x U
    blind := fun x c i U => if U = G.plus then (M x.1.1).2 (x.1.2, x.2) c i else t.blind x c i U }
theorem mean_patch (g : G.Streams → ℝ≥0∞) :
    mean (unif G.Streams) g = mean (unif G.Streams) fun t => mean (unif (G.Dg → Cell G)) fun M => g (patch t M) := by
  let e : G.Streams × (G.Dg → Cell G) ≃ G.Streams × (G.Dg → Cell G) := Involutive.toPerm
    (fun x => (patch x.1 x.2, fun d => (fun k => x.1.mask (d, k) G.plus, fun k c i => x.1.blind ((d, k.1), k.2) c i G.plus))) fun ⟨t, M⟩ => by
      refine Prod.ext ?_ (by simp [patch])
      obtain ⟨m, b, _, _, _, _⟩ := t
      simp only [patch, Streams.mk.injEq, and_true]
      constructor
      · funext x U; split_ifs with q <;> simp [q]
      · funext x c i U; split_ifs with q <;> simp [q]
  calc _ = mean (unif (G.Streams × (G.Dg → Cell G))) fun x => g x.1 := by simp only [mean_unif_prod, mean_const]
    _ = mean (unif (G.Streams × (G.Dg → Cell G))) fun x => g (e x).1 := (mean_unif_equiv e fun x => g x.1).symm
    _ = _ := mean_unif_prod fun x => g (e x).1

/-- The name of a batch and its last digest, as labels. -/
def Link (f : J.E.Func) (x y : G.Dg) : Prop := ∃ rid p, First f rid p ∧ x = J.digest rid ∧ y = J.digest p.1
theorem close_patch {f : J.E.Func} (c : Good st f) (t : G.Streams) {M M' : G.Dg → Cell G} (e : ∀ x y, Link f x y → M x = M' y) (i) :
    Close (st.party i).books (reads (patch t M) st i) (moved (patch t M') st i) := by
  have cell (x : G.Tag) (o : Has (st.party i).books x) : M (label (st.party i).books x.1) = M' x.1 := by
    obtain ⟨B, m, g⟩ := o
    rcases q : byDigest (st.party i).books x.1 with _ | b
    · simpa [g] using List.findIdx?_eq_none_iff.1 q B m
    obtain ⟨B', m', g'⟩ := byDigest_some q
    obtain ⟨out, k, d⟩ := Option.map_eq_some_iff.1 g'
    obtain ⟨y, p⟩ := (c.fine i).passed B' (List.mem_of_getElem? m') out k
    rw [label, q, Option.bind_some, m']
    exact e _ _ ⟨_, _, p, rfl, d.symm⟩
  refine ⟨?_, ?_, fun x o => ?_, fun x o n => ?_⟩
  any_goals rcases q : st.known with _ | k <;> simp only [reads, moved, labelled, Streams.mix, q, Option.elim, patch]
  any_goals
    funext U
    split_ifs <;> simp only [cell x o]
  all_goals
    funext r j U
    split_ifs <;> simp only [cell x o]

theorem relabels (t : G.Streams) : Relabels (fun M => under (world J h) (quiet H a s (reads (patch t M))))
    (fun M => under (world J h) (quiet H a s (moved (patch t M)))) (fun u => Good u.1.st (func u.2.2))
    fun u => Link (func u.2.2) where
  one u c := ⟨fun _ _ _ ⟨r, p, f, e, q⟩ ⟨r', p', f', e', q'⟩ => by
      obtain rfl := J.digest.injective (e.symm.trans e')
      rw [q, q', f.unique f'], fun _ _ _ ⟨r, p, f, e, q⟩ ⟨r', p', f', e', q'⟩ => by
      rw [e, e', c.apart.names _ _ _ _ f f' (J.digest.injective (q.symm.trans q'))]⟩
  keeps M x u c r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := quiet_good x u.1 u.2 c y hy
    exact ⟨this.1, fun _ _ ⟨r, p, f, e⟩ => ⟨r, p, this.2.first _ _ f, e⟩⟩
  same M M' x u c e := by simp only [under, quiet_congr c (close_patch c t e) x]
end Label

open Label in
theorem relabel : Relabel := by
  intro H Γ G J h a s α B F
  have whole (streams : J.State → G.H → G.Streams) : mean (ran J h (plays H a s streams B)) F =
      mean (lawWith (under (world J h) (quiet H a s streams)) B (Quiet.start J, fun _ => none, first J h))
        fun r => F ((r.1, r.2.1.st), r.2.2.2) :=
    (mean_lawWith_map (watched J h).answer F _ _ _).trans ((mean_lawWith_serve (watched J h).answer _ _ _ _ _).trans
      ((mean_lawWith_map (world J h) _ _ _ _).trans (mean_lawWith_serve (world J h) _ B _ _ _)))
  simp only [whole]
  rw [mean_patch, mean_patch fun hid => mean (lawWith (under (world J h) (quiet H a s (moved hid))) B _) _]
  refine congrArg _ (funext fun t => (relabels t).run _ B ⟨first_apart, fun i => ⟨rfl, nofun, nofun, nofun, nofun, nofun⟩⟩ ?_)
  rintro _ _ ⟨_, _, ⟨_, e, _⟩, _⟩
  cases e
end ExactSeeds.Robust.Join.Proof
