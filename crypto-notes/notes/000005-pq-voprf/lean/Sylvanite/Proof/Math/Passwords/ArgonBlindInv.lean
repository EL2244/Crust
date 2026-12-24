import Sylvanite.Proof.Math.Passwords.ArgonBlindWatch
import Sylvanite.Proof.Math.Passwords.ArgonTwistInv
/-! Two ties of one argument of Argon2id come from a new value that met a named string. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Pw.Raid.Argon.Watching
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate} {π : Par}

/-! ### An invariant of the simulator's state through the game on cells -/
section
variable {X : Uc.Simulator M (ef.world ob blank) Leak} {ρ : Type}
  {Tr : ∀ q : MQ ef blank, ρ → MR ef blank q → ρ → Prop} {I : X.σ → ρ → Prop}
  (hs : ∀ q t s r, I t r → Along Tr (fun o r => I o.2.1 r) (simA ef ob blank X π true q t s) r)
  (hb : ∀ b t r y r', Tr (.inl (.inr (.inl b))) r y r' → I t r → I t r')
  (he : ∀ q t r y r', Tr (.inr q) r y r' → I t r → I t r')
include hs hb he

theorem tcall_along (q s r) (h : I s.2.1 r) :
    Along Tr (fun o r => I o.2.2.1 r) (tcall ef ob blank hard S X ver π true q s) r := by
  obtain ⟨l, t, f, a⟩ := s
  rcases q with _ | _ | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j | ⟨nm, z⟩ | _ | _ | _, resp⟩
  case oprf.finalize.inl =>
    cases e : f.sessions[j]?.join with
    | none => simp only [tcall, e]; exact h
    | some s =>
      rw [Raid.Sync.tcall_fin true e]
      refine (hs _ _ _ _ h).bind fun o r h => ?_
      unfold Raid.Sync.fin2
      split <;> exact h
  all_goals simp only [tcall]
  · exact fun y r' e => hb _ _ _ _ _ e h
  · split_ifs
    exacts [fun y r' e => he _ _ _ _ _ e h, fun _ _ => h]
  · exact h
  · exact (hs _ _ _ _ h).bind fun _ _ h => h
  · split_ifs
    · exact h
    · exact (hs _ _ _ _ h).map fun _ _ h => h
  · split_ifs
    · exact h
    · refine (hs _ _ _ _ h).bind fun o r h => ?_
      split_ifs
      · exact h
      · exact (hs _ _ _ _ h).bind fun _ _ h => h
  · exact (hs _ _ _ _ h).bind fun _ _ h => h
  · split
    · exact h
    · exact (hs _ _ _ _ h).bind fun _ _ h => h
  · split
    · split_ifs
      · exact h
      · exact fun y r' e => he _ _ _ _ _ e h
    · exact h
  · exact h
  · exact h
  · split
    · split_ifs
      · exact fun y r' e => he _ _ _ _ _ e h
      · exact h
    · exact h

theorem top_along {b} (A : Adv M Leak Op Op.Ans α) {r} (h : I X.init r) :
    Along Tr (fun o r => I o.2.2.2.1 r) (top ef ob blank hard S X ver shape rates π true b A) r := by
  refine Along.sim_keep (fun (s : GS ef ob blank X) r => I s.2.2.1 r) ?_ A h
  rintro (q | q | q) ⟨s, l, t, f, a⟩ r h
  · exact (hs _ _ _ _ h).map fun _ _ h => h
  · simp only [tstep]
    refine (Along.sim_keep (fun (s : TS ef ob blank X) r => I s.2.1 r) (tcall_along hs hb he) _
      (t := (l, t, f, before shape π true q s f a)) h).bind fun o r h => ?_
    rw [← (after_sim (π := π) true q s o.1.2 o.2).1] at h
    refine Along.map (Φ := fun s r => I s.2.2.1 r) ?_ fun _ _ h => h
    unfold drawn
    split
    · exact fun y r' e => hb _ _ _ _ _ e h
    · exact h
  · exact h
end

/-! ### The invariant -/
variable (ob) in
structure Ok (l : List (Entry O)) (w : Watch O) : Prop where
  named : ∀ t y, w.F t = some y → ob y ∈ w.V
  apart : w.hit ∨ ∀ t y t' y', w.F t = some y → w.F t' = some y' → ob y = ob y' → t = t'
  loose : ∀ a m, .inl (a, none, m) ∈ l → a.2.2 ∈ w.V ∧ (w.hit ∨ ∀ t y, w.F t = some y → ob y ≠ a.2.2)
  tied : ∀ a p m, .inl (a, some p, m) ∈ l → ∃ y, w.F p = some y ∧ ob y = a.2.2

omit [Fintype O] [Nonempty O] [AddCommGroup O] in
theorem TrF.keeps {t w y w'} (h : TrF ob t w y w') : w'.F t = some y ∧ (∀ u z, w.F u = some z → w'.F u = some z) ∧
    ∀ u z, w'.F u = some z → u = t ∨ w.F u = some z := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨e, fun _ _ => id, fun _ _ => .inr⟩
  · refine ⟨by simp, fun u z k => ?_, fun u z k => ?_⟩ <;> by_cases c : u = t
    · subst c; simp [e] at k
    · simpa [c] using k
    · exact .inl c
    · exact .inr (by simpa [c] using k)

omit [Fintype O] [Nonempty O] [AddCommGroup O] in
theorem Ok.read {l t w y w'} (k : Ok ob l w) (h : TrF ob t w y w') : Ok ob l w' := by
  have ke := h.keeps
  rcases h with ⟨-, rfl⟩ | ⟨e, rfl⟩
  · exact k
  have split : ∀ u z, Function.update w.F t (some y) u = some z → (u = t ∧ z = y) ∨ w.F u = some z := fun u z x =>
    (ke.2.2 u z x).imp_left fun c => ⟨c, by subst c; simpa using x.symm⟩
  refine ⟨fun u z x => ?_, ?_, fun a m x => ⟨.tail _ (k.loose a m x).1, ?_⟩, fun a p m x =>
    (k.tied a p m x).imp fun z c => ⟨ke.2.1 _ _ c.1, c.2⟩⟩
  · rcases split u z x with ⟨-, rfl⟩ | c
    exacts [.head _, .tail _ (k.named _ _ c)]
  · by_cases g : w.hit ∨ ob y ∈ w.V
    · exact .inl g
    refine .inr fun u z u' z' x x' c => ?_
    rcases split u z x with ⟨a, b⟩ | a <;> rcases split u' z' x' with ⟨a', b'⟩ | a'
    · exact a.trans a'.symm
    · exact absurd (.inr (b ▸ c ▸ k.named _ _ a')) g
    · exact absurd (.inr (b' ▸ c ▸ k.named _ _ a)) g
    · exact (k.apart.resolve_left fun c => g (.inl c)) _ _ _ _ a a' c
  · by_cases g : w.hit ∨ ob y ∈ w.V
    · exact .inl g
    refine .inr fun u z c d => ?_
    rcases split u z c with ⟨-, rfl⟩ | c
    · exact g (.inr (d ▸ (k.loose a m x).1))
    · exact ((k.loose a m x).2.resolve_left fun c => g (.inl c)) _ _ c d

omit [Fintype O] [Nonempty O] [AddCommGroup O] in
theorem Ok.clash {l w φ} (k : Ok ob l w) (hφ : ∀ u, .inr u ∈ l → w.F u.1 = some (φ u.1)) (h : Clash ob φ l) : w.hit := by
  by_contra g
  have val : ∀ e ∈ l, ∀ p, e.tie = some p → ∃ y, w.F p = some y ∧ ob y = (e.name ob φ).2.2 := by
    rintro (⟨a, _, m⟩ | u) x p ⟨⟩
    exacts [k.tied a p m x, ⟨_, hφ u x, rfl⟩]
  have no : ∀ e ∈ l, e.tie = none → ∀ p y, w.F p = some y → ob y ≠ (e.name ob φ).2.2 := by
    rintro (⟨a, _, m⟩ | u) x ⟨⟩
    exact (k.loose a m x).2.resolve_left g
  obtain ⟨e, x, e', x', n, t⟩ := h
  cases c : e.tie <;> cases c' : e'.tie
  · exact t (c.trans c'.symm)
  · obtain ⟨y, a, b⟩ := val _ x' _ c'; exact no _ x c _ _ a (n ▸ b)
  · obtain ⟨y, a, b⟩ := val _ x _ c; exact no _ x' c' _ _ a (n ▸ b)
  · obtain ⟨y, a, b⟩ := val _ x _ c
    obtain ⟨y', a', b'⟩ := val _ x' _ c'
    exact t (by rw [c, c', k.apart.resolve_left g _ _ _ _ a a' (by rw [b, b', n])])

variable (ob) in
def TrP (p : Point) (w : Watch O) (y : O) (w' : Watch O) : Prop :=
  match dec (O := O) p with
  | some (.inl t) => TrF ob t w y w'
  | some (.inr (.inl e)) => w' = w.name e.1
  | _ => w' = w

variable (ef ob blank) in
def TrW : ∀ q : MQ ef blank, Watch O → MR ef blank q → Watch O → Prop
  | .inl (.inr (.inr p)), w, y, w' => TrP ob p w y w'
  | _, w, _, w' => w' = w
variable (ef ob blank) in
def TrM (q : MQ ef blank) (s : List (Entry O) × Watch O) (y : MR ef blank q) (s' : List (Entry O) × Watch O) : Prop :=
  s'.1 = noteC ef blank q s.1 ∧ TrW ef ob blank q s.2 y s'.2

omit [AddCommGroup O] in
theorem enc_inj : Function.Injective (enc (O := O)) := fun a b e => by
  simp only [enc, Prod.mk.injEq, Index.other.injEq, and_true] at e
  exact (exists_injective_nat (Res O)).choose_spec (by simpa using congrArg List.length e)
omit [AddCommGroup O] in
theorem dec_enc' (r : Res O) : dec (enc r) = some r := Function.partialInv_left enc_inj r
omit [AddCommGroup O] in
theorem dec_own' (i t) : dec (O := O) (.own i, t) = none := by
  simp [dec, Function.partialInv, enc]

variable (ef ob blank) in
/-- The simulator's calls, after the functionality's access control. -/
def TrS : ∀ q : ((ef.world ob blank).M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple, List (Entry O) × Watch O →
    SumR (SumR (ef.world ob blank).M.RE (SumR H fun _ => O)) (fun _ => Option O) q → List (Entry O) × Watch O → Prop
  | .inl (.inr (.inr (.other r k, p))), s, y, s' => TrM ef ob blank (.inl (.inr (.inr (.other r k, p)))) s y s'
  | _, s, _, s' => s' = s

theorem readOwn_along (t f a s) : Along (TrM ef ob blank) (fun _ s' => s' = s) (readOwn ef blank π true t f a) s := by
  unfold readOwn; dsimp only
  split_ifs
  · rfl
  · rintro y ⟨l, w⟩ ⟨e, e'⟩
    simp only [noteC, TrW, TrP, dec_own'] at e e'
    exact Prod.ext e e'

theorem acc_along (q u s) :
    Along (TrM ef ob blank) (fun o s' => TrS ef ob blank q s o.1 s') (acc ef ob blank π true q u) s := by
  rcases q with (e | b | ⟨i | ⟨r, k⟩, p⟩) | t
  · exact fun _ _ e => Prod.ext e.1 e.2
  · exact fun _ _ e => Prod.ext e.1 e.2
  · simp only [acc]; split_ifs
    · rfl
    · exact readOwn_along ..
  · simp only [acc, Uc.Fn.locked]; exact fun _ _ e => e
  · simp only [acc]; split
    · exact (readOwn_along ..).map fun _ _ e => e
    · rfl

variable (ob) in
structure Sees (l : Seen O) (s : List (Entry O) × Watch O) : Prop where
  ok : Ok ob s.1 s.2
  val : ∀ e ∈ l, s.2.F e.1 = some e.2.1
  all : ∀ t y, s.2.F t = some y → ∃ e ∈ l, e.1 = t

theorem rd_enc (r : Res O) (s) : Along (TrS ef ob blank) (TrM ef ob blank (.inl (.inr (.inr (enc r)))) s)
    (rd ef ob blank (enc r)) s := fun _ _ e => e

theorem rdF_along {l s} (h : Sees ob l s) (t m) : Along (TrS ef ob blank) (fun y s => Sees ob (l ++ [(t, y, m)]) s)
    (rd ef ob blank (enc (O := O) (.inl t))) s := by
  refine (rd_enc _ s).mono ?_
  rintro y ⟨l', w⟩ ⟨e, e'⟩
  simp only [noteC, TrW, TrP, dec_enc'] at e e'
  subst e
  have k := e'.keeps
  refine ⟨h.ok.read e', fun x m => (List.mem_append.1 m).elim (fun m => k.2.1 _ _ (h.val x m)) fun m => ?_, fun u z c => ?_⟩
  · cases List.mem_singleton.1 m; exact k.1
  · rcases k.2.2 u z c with rfl | c
    · exact ⟨_, List.mem_append_right _ (.head _), rfl⟩
    · exact (h.all u z c).imp fun _ d => ⟨List.mem_append_left _ d.1, d.2⟩

theorem rdA_along {l s} (h : Sees ob l s) (a : Arg) (k) (m : O)
    (hk : (k = none ∧ ∀ e ∈ l, ob e.2.1 ≠ a.2.2) ∨ ∃ e ∈ l, k = some e.1 ∧ ob e.2.1 = a.2.2) :
    Along (TrS ef ob blank) (fun _ s => Sees ob l s) (rd ef ob blank (enc (.inr (.inl (a, k, m))))) s := by
  refine (rd_enc _ s).mono ?_
  rintro y ⟨l', w⟩ ⟨e, e'⟩
  simp only [noteC, TrW, TrP, dec_enc'] at e e'
  subst e e'
  refine ⟨⟨fun t y c => .tail _ (h.ok.named t y c), h.ok.apart, fun b n x => ?_, fun b p n x => ?_⟩, h.val, h.all⟩
  · rcases List.mem_cons.1 x with c | x
    · cases c
      refine ⟨.head _, .inr fun t y c => ?_⟩
      obtain ⟨e, m, rfl⟩ := h.all t y c
      obtain rfl : y = e.2.1 := Option.some.inj (c.symm.trans (h.val e m))
      rcases hk with hk | ⟨_, -, ⟨⟩, -⟩
      exact hk.2 e m
    · exact ⟨.tail _ (h.ok.loose b n x).1, (h.ok.loose b n x).2⟩
  · rcases List.mem_cons.1 x with c | x
    · cases c
      rcases hk with ⟨⟨⟩, -⟩ | ⟨e, m, ⟨⟩, c⟩
      exact ⟨_, h.val e m, c⟩
    · exact h.ok.tied b p n x

variable {X : Uc.Simulator M (ef.world ob blank) Leak}

theorem coded_along (q t s) (h : Sees ob t.2.2 s) :
    Along (TrS ef ob blank) (fun o s => Sees ob o.2.2.2 s) ((codedSim ef ob blank X).step q t) s := by
  have pass : ∀ q, Along (TrS ef ob blank) (fun o s => Sees ob o.2.2.2 s) (pass ef ob blank X
      (fun t => rd ef ob blank (enc (O := O) (.inl t))) (fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))) q t) s :=
    fun q => by
      refine (Along.sim_keep (Sees ob) ?_ _ h).map fun _ _ e => e
      rintro ((e | b | ⟨i | ⟨r, k⟩, p⟩) | t) l s h <;> simp only [inner]
      · rintro _ _ rfl; exact h
      · rintro _ _ rfl; exact h
      · split_ifs
        · exact (rdF_along h _ _).map fun _ _ e => e
        · exact h
      · refine (rd_enc _ s).map ?_
        rintro y ⟨l', w⟩ ⟨e, e'⟩
        simp only [noteC, TrW, TrP, dec_enc'] at e e'
        subst e e'; exact h
      · split_ifs
        · exact (rdF_along h _ _).map fun _ _ e => e
        · rintro (_ | y) _ rfl
          · exact h
          · exact (rdF_along h _ _).map fun _ _ e => e
  rcases q with ((q | a) | q) | q
  case inl.inl.inr =>
    refine Along.map (Φ := fun _ s => Sees ob t.2.2 s) ?_ fun _ _ e => e
    unfold argCall
    split
    · rename_i e
      exact (rdA_along h a _ _ (.inl ⟨rfl, fun x m => by simpa using List.find?_eq_none.1 e x m⟩)).map fun _ _ e => e
    · rename_i x e
      have k : ∀ m : O, Along (TrS ef ob blank) (fun _ s => Sees ob t.2.2 s)
          (ob <$> rd ef ob blank (enc (.inr (.inl (a, some x.1, m))))) s := fun m => (rdA_along h a _ m
        (.inr ⟨x, List.mem_of_find?_eq_some e, rfl, by simpa using List.find?_some e⟩)).map fun _ _ e => e
      split_ifs
      · rintro y _ rfl; exact k y
      · exact k _
  exacts [pass (.inl q), pass (.inl (.inr q)), pass (.inr q)]

theorem top_ok {b} (A : Adv (argM M) Leak Op Op.Ans α) :
    Along (TrM ef ob blank) (fun _ s => Ok ob s.1 s.2)
      (top ef ob blank hard S (codedSim ef ob blank X) ver shape rates π true b A) ([], ⟨[], fun _ => none, False⟩) := by
  refine (top_along (X := codedSim ef ob blank X) (I := fun t s => Sees ob t.2.2 s) (fun q t u s h => ?_) ?_ ?_ A
    ⟨⟨by simp, .inr (by simp), by simp, by simp⟩, fun _ m => (List.not_mem_nil m).elim, by simp⟩).mono fun _ _ e => e.ok
  · exact (Along.sim_free acc_along (coded_along q t s h)).map fun _ _ e => e
  · rintro _ _ _ _ ⟨_, _⟩ ⟨rfl, rfl⟩ h; exact h
  · rintro (q | e) _ _ _ ⟨_, _⟩ ⟨rfl, rfl⟩ h
    · exact ⟨⟨h.ok.named, h.ok.apart, fun a m x => h.ok.loose a m (by simpa [noteC] using x),
        fun a p m x => h.ok.tied a p m (by simpa [noteC] using x)⟩, h.val, h.all⟩
    · exact h

end Sylvanite.Pw.Raid.Argon.Watching
