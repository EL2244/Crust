import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.Many.Project
import Graupel.Adaptive.Keygen.Proof.Net.Engine
/-! # The numbers of the sessions: programs with tame calls, and the final tags of the runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Number
open Classical Finset Function Common
open Moulin.Engine (Crs PartyProg scene)
open Graupel.Keygen.Program (rules)
open MoulinUnaided.EngineWire (Shape)
open Net (Seat Base World)
open NetBack (advance settle begin goes)
open Many (get_put length_put)

/-! ## Programs whose calls all meet a test -/
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop}
def Uses (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Uses ok (k b)
  | .ask x k => ok x ∧ ∀ v, Uses ok (k v)
theorem Uses.bind {p : Prog Q R α} {f : α → Prog Q R β} (e : Uses ok p) (e' : ∀ a, Uses ok (f a)) : Uses ok (p >>= f) := by
  show Uses ok (p.bind f)
  induction p with
  | ret a => exact e' a
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1, fun v => ih v (e.2 v)⟩
theorem Uses.map {p : Prog Q R α} {f : α → β} (e : Uses ok p) : Uses ok (f <$> p) := e.bind fun _ => trivial
theorem Uses.call {x : Q} (e : ok x) : Uses ok (call x : Prog Q R _) := ⟨e, fun _ => trivial⟩
theorem Uses.all (p : Prog Q R α) : Uses (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem Uses.via {p : Prog Q R α} (e : Uses ok p) {g : (x : Q) → Prog Q' R' (R x)} (e' : ∀ x, ok x → Uses ok' (g x)) : Uses ok' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact (e' x e.1).bind fun v => ih v (e.2 v)
theorem Uses.serve {p : Prog Q R α} (e : Uses ok p) {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (e' : ∀ x s, ok x → Uses ok' (g x s)) (s : σ) :
    Uses ok' (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b) s
  | ask x k ih => exact (e' x s e.1).bind fun v => ih v.1 (e.2 _) v.2
theorem Uses.list {γ : Type} {f : γ → Prog Q R α} (e : ∀ a, Uses ok (f a)) (l : List γ) : Uses ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (e a).bind fun _ => ih.bind fun _ => trivial
theorem Uses.each {n : ℕ} {f : Fin n → Prog Q R α} (e : ∀ a, Uses ok (f a)) : Uses ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (e 0).bind fun _ => (ih fun a => e a.succ).bind fun _ => trivial
theorem Uses.keeps {p : Prog Q R α} (e : Uses ok p) {H : (x : Q) → σ → PMF (R x × σ)} {I : σ → Prop}
    (step : ∀ x s, ok x → I s → ∀ r ∈ (H x s).support, I r.2) {s : σ} (i : I s) : ∀ r ∈ (lawWith H p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r m; rwa [mem_lawWith_pure.1 m]
  | draw l k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (e b) i r m
  | ask x k ih => intro r m; obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y.1 (e.2 _) (step x s e.1 i y hy) r m
theorem Uses.same {p : Prog Q R α} (e : Uses ok p) {H H' : (x : Q) → σ → PMF (R x × σ)} (step : ∀ x s, ok x → H x s = H' x s) (s : σ) :
    lawWith H p s = lawWith H' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (PMF.bind _) (funext fun b => ih b (e b) s)
  | ask x k ih => exact (congrArg (PMF.bind · _) (step x s e.1)).trans (congrArg (PMF.bind _) (funext fun y => ih y.1 (e.2 _) y.2))
theorem mem_list {γ : Type} {H : (x : Q) → σ → PMF (R x × σ)} {f : γ → Prog Q R α} {g : γ → β} {g' : α → β}
    (e : ∀ a s, ∀ r ∈ (lawWith H (f a) s).support, g' r.1 = g a) (l : List γ) (s : σ) :
    ∀ r ∈ (lawWith H (l.mapM f) s).support, r.1.map g' = l.map g := by
  induction l generalizing s with
  | nil => intro r m; rw [show r = _ from mem_lawWith_pure.1 m]; rfl
  | cons a l ih =>
    intro r m
    rw [List.mapM_cons] at m
    obtain ⟨y, hy, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨z, hz, m⟩ := mem_lawWith_seq.1 m
    rw [show r = _ from mem_lawWith_pure.1 m]
    exact congrArg₂ List.cons (e a s y hy) (ih _ z hz)
end

/-! ## Final tags -/
variable {N : ℕ} (n : ℕ)
/-- Run i of party j has ended on the digest d. -/
def Final (w : World N) (j : Seat N) (d : Net.Digest N) (i : ℕ) : Prop := ∃ a, (w.runs j)[i]? = some a ∧ a.dg = d ∧ a.wait = none
/-- Each run has its own nonce and sends no final echo while it goes on, and each final tag lies on the digest of a run that has ended. -/
structure Ended (w : World N) : Prop where
  few : ∀ j, (w.runs j).length ≤ n
  nonce : ∀ j (i : ℕ) (a : Net.Run N), (w.runs j)[i]? = some a → ∀ r ∈ a.dg.getLast?, r.nonces j = .inl i
  shape : ∀ j (i : ℕ) (a : Net.Run N), (w.runs j)[i]? = some a → ∀ y ∈ a.wait, ∀ r, ∃ u v, Shape u v (y.2 r).run
  final : ∀ j d, (j, .final, d) ∈ w.tags → ∃ i, Final w j d i
variable {n} {w : World N} (e : Ended n w)
theorem shape_advance {G : Moulin.Engine.Setup} {α : Type} {u v} {p : PartyProg G α} (s : Shape u v p) (t) :
    ∀ y ∈ (advance p t).support, ∀ m k, y.1 = .inr (m, k) → m.echo ≠ some .final ∧ ∀ r, ∃ u v, Shape u v (k r) := by
  induction s generalizing t with
  | ret a b x => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]; nofun
  | coin m f _ ih => intro y m; obtain ⟨i, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih i _ y m
  | draw m f _ ih =>
    intro y m
    obtain ⟨z, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih z _ y m
  | send m f _ up next =>
    intro y q
    rw [(PMF.mem_support_pure_iff ..).1 q]
    rintro _ _ ⟨⟩
    exact ⟨fun q => (up _ q).2.1 rfl, fun r => ⟨_, _, next r⟩⟩
include e
theorem Ended.put {j i a x} (lt : i < (w.runs j).length) (free : ∀ d, (j, .final, d) ∈ w.tags → ∃ i' ≠ i, Final w j d i')
    (nonce : ∀ r ∈ a.dg.getLast?, r.nonces j = .inl i) (shape : ∀ y ∈ a.wait, ∀ r, ∃ u v, Shape u v (y.2 r).run)
    (last : x = some .final → a.wait = none) : w.tags ⊆ (w.put j i a x).tags ∧ Ended n (w.put j i a x) := by
  refine ⟨List.subset_append_right .., fun j' => (length_put ..).trans_le (e.few j'), fun j' i' a' run => ?_, fun j' i' a' run => ?_,
    fun j' d q => ?_⟩
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact f.1 ▸ f.2.1 ▸ nonce
    · exact e.nonce j' i' a' run
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact shape
    · exact e.shape j' i' a' run
  · rcases List.mem_append.1 q with z | z
    · obtain ⟨_, q', ⟨⟩⟩ := List.mem_map.1 z
      exact ⟨i, a, by rw [get_put, if_pos ⟨rfl, rfl, lt⟩], rfl, last (Option.mem_toList.1 q')⟩
    · by_cases f : j' = j
      · subst f
        obtain ⟨i', ne, b, run, u⟩ := free d z
        exact ⟨i', b, by rw [get_put, if_neg fun f => ne f.2.1]; exact run, u⟩
      · obtain ⟨i', b, run, u⟩ := e.final j' d z
        exact ⟨i', b, by rw [get_put, if_neg fun g => f g.1]; exact run, u⟩
theorem Ended.settle {j i d p u v} (lt : i < (w.runs j).length) (free : ∀ d, (j, .final, d) ∈ w.tags → ∃ i' ≠ i, Final w j d i')
    (nonce : ∀ r ∈ List.getLast? d, r.nonces j = .inl i) (shape : Shape u v (OptionT.run p)) :
    ∀ r ∈ (settle w j i d p).support, w.tags ⊆ r.2.tags ∧ Ended n r.2 := fun r m => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have next := shape_advance shape _ y hy
  have e' : Ended n { w with tape := update w.tape j y.2 } := ⟨e.few, e.nonce, e.shape, e.final⟩
  obtain ⟨(_ | k) | ⟨z, k⟩, t⟩ := y
  · exact e'.put lt free nonce nofun nofun
  · exact e'.put lt free nonce nofun fun _ => rfl
  · exact e'.put lt free nonce (fun _ q => by cases q; exact (next z k rfl).2) fun q => ((next z k rfl).1 q).elim
attribute [local irreducible] Moulin.Engine.Scene.party NetBack.settle in
theorem Ended.begin (s : Crs (Base N)) {j} (l : (w.runs j).length < n) :
    ∀ r ∈ (begin N s j (w.runs j).length (w.fresh j)).support, w.tags ⊆ r.2.2.tags ∧ Ended n r.2.2 := fun r m => by
  have old {j'} {i : ℕ} {a : Net.Run N} (run : ((w.fresh j).runs j')[i]? = some a) : (w.runs j')[i]? = some a ∨ a = ⟨[], none, none⟩ := by
    by_cases f : j' = j
    · subst f
      simp only [World.fresh, update_self, List.getElem?_append] at run
      split_ifs at run
      exacts [.inl run, .inr (List.mem_singleton.1 (List.mem_of_getElem? run))]
    · exact .inl (by simpa only [World.fresh, update_of_ne f] using run)
  have new {j' d i} (f : Final w j' d i) : Final (w.fresh j) j' d i := by
    obtain ⟨a, run, u⟩ := f
    refine ⟨a, ?_, u⟩
    by_cases f : j' = j
    · subst f; simp only [World.fresh, update_self, List.getElem?_append_left (List.getElem?_eq_some_iff.1 run).1, run]
    · simpa only [World.fresh, update_of_ne f] using run
  have fresh : Ended n (w.fresh j) := by
    refine ⟨fun j' => ?_, fun j' i a run => ?_, fun j' i a run => ?_, fun j' d q => (e.final j' d q).imp fun _ => new⟩
    · by_cases f : j' = j
      · subst f; simpa [World.fresh] using l
      · simpa only [World.fresh, update_of_ne f] using e.few j'
    · exact (old run).elim (e.nonce j' i a) fun q => q ▸ nofun
    · exact (old run).elim (e.shape j' i a) fun q => q ▸ nofun
  obtain ⟨⟨x | y, t⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have ok : (Net.task (Base N)).Ok := ⟨nofun, fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩, by simp, le_rfl, by omega, dvd_rfl⟩
    refine Ended.settle (w := { w.fresh j with tape := update (w.fresh j).tape j t }) ⟨fresh.few, fresh.nonce, fresh.shape, fresh.final⟩
      (d := []) (by simp [World.fresh]) (fun d q => ?_) nofun
      ((MoulinUnaided.EngineWire.shapes _ (rules N N ∅ 0 0) s _ j (fun t _ => Keygen.Program.fits _ t) ok).1 x) z hz
    obtain ⟨i, f⟩ := e.final j d q
    exact ⟨i, (List.getElem?_eq_some_iff.1 f.choose_spec.1).1.ne, new f⟩
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨List.Subset.refl _, fresh⟩
theorem Ended.reply {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ)) {C toss b y t} :
    ∀ r ∈ (lawWith g (Net.engine N n C toss b (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w) t).support,
      w.tags ⊆ r.1.2.tags ∧ Ended n r.1.2 := fun r m => by
  obtain ⟨j, i, z, held⟩ := y
  simp only [Net.engine] at m
  rcases run : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [run] at m
  · rw [mem_lawWith_pure.1 m]; exact ⟨List.Subset.refl _, e⟩
  replace run := (Option.mem_filter_iff.1 run).1
  rcases wait : a.wait with _ | y <;> rw [Option.elim_some, wait] at m
  · rw [mem_lawWith_pure.1 m]; exact ⟨List.Subset.refl _, e⟩
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have free (d) (q : (j, .final, d) ∈ w.tags) : ∃ i' ≠ i, Final w j d i' := by
    obtain ⟨i', b, run', u, stop⟩ := e.final j d q
    refine ⟨i', ?_, b, run', u, stop⟩
    rintro rfl
    cases run.symm.trans run'
    cases wait.symm.trans stop
  rw [Option.elim_some] at m
  split_ifs at m with l
  · obtain ⟨c, -, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨u, v, shape⟩ := e.shape j i a run y wait ⟨z.body, held, 0, c.1, 0, none⟩
    refine e.settle lt free (Net.nonce_last (e.nonce j i a run) fun q => (l.1 q).1) (u := u) (v := v) ?_ _ (mem_lawWith_sample.1 m).1
    rw [wait]; exact shape
  · rw [mem_lawWith_pure.1 m]; exact e.put lt free (e.nonce j i a run) nofun nofun
/-- At most n digests have a final tag of one party. -/
theorem Ended.count {h : Seat N} {l : List (Net.Digest N)} (nodup : l.Nodup) (all : ∀ d ∈ l, (h, .final, d) ∈ w.tags) : l.length ≤ n := by
  choose! f hf using fun d q => e.final h d (all d q)
  rw [← List.toFinset_card_of_nodup nodup, ← card_range n]
  refine card_le_card_of_injOn f (fun d q => ?_) fun d q d' q' u => ?_
  · obtain ⟨a, run, -⟩ := hf d (List.mem_toFinset.1 q)
    exact mem_coe.2 (mem_range.2 ((List.getElem?_eq_some_iff.1 run).1.trans_le (e.few h)))
  · obtain ⟨a, run, v, -⟩ := hf d (List.mem_toFinset.1 q)
    obtain ⟨a', run', v', -⟩ := hf d' (List.mem_toFinset.1 q')
    cases run.symm.trans (u ▸ run')
    exact v.symm.trans v'
/-- One digest of run m of h has a final tag of h. -/
theorem Ended.unique {h : Seat N} {m d d'} (t : Many.Target N h m d) (t' : Many.Target N h m d') (q : (h, .final, d) ∈ w.tags)
    (q' : (h, .final, d') ∈ w.tags) : d = d' := by
  have one {d} (t : Many.Target N h m d) (q : (h, .final, d) ∈ w.tags) : Final w h d m := by
    obtain ⟨i, a, run, rfl, u⟩ := e.final h d q
    obtain ⟨r, last, v⟩ := t
    cases (e.nonce h i a run r last).symm.trans v
    exact ⟨a, run, rfl, u⟩
  obtain ⟨a, run, v, -⟩ := one t q
  obtain ⟨a', run', v', -⟩ := one t' q'
  cases run.symm.trans run'
  exact v.symm.trans v'
end Graupel.Adaptive.Keygen.ManyBack.Number
