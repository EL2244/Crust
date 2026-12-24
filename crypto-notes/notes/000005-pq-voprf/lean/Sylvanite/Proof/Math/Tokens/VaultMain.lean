import Sylvanite.Proof.Math.Tokens.VaultSym
import Sylvanite.Proof.Math.Final.ClientLim
/-! The bound for the vault, and the queries of its reductions. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {ρ : Type}

/-- The vault commutes with any honest programs that answer its calls. -/
theorem drive_vault (g : ∀ q : Cli Sides, ρ → M.Prog (q.Ans Leak × ρ)) (be : ∀ q : Cli Sides, ρ → Comp Q R (q.Ans Leak × ρ))
    (e : ∀ q s, g q s = hon (be q s)) (f gate b) (q : VQ) (v : V) (s : ρ) :
    (fun o => (o.1.1, o.1.2.1, o.2)) <$> drive g (vault S f gate b q (v, ())) s =
      hon (eager S be id f gate b q (v, s)) := by
  cases q with
  | load => simp [vault, eager, load, e, map_def]
  | alloc => simp [vault, eager, map_def]
  | start =>
    simp only [vault, eager, start]
    split
    · split_ifs
      · simp [e, map_def]
      · rfl
    · rfl
  | finish =>
    simp only [vault, eager, finish]
    split
    · rfl
    · split
      · rfl
      · simp [e, map_def]
  | reveal =>
    simp only [vault, eager]
    split
    · cases f <;> simp [auth, map_def]
    · rfl
  | pair =>
    simp only [vault, eager]
    split
    · split
      · cases f <;> simp [auth, map_def]
      · rfl
    · rfl

theorem drive_wrap_vault (g : ∀ q : Cli Sides, ρ → M.Prog (q.Ans Leak × ρ))
    (be : ∀ q : Cli Sides, ρ → Comp Q R (q.Ans Leak × ρ)) (e : ∀ q s, g q s = hon (be q s)) (f gate b)
    (A : VAdv M Leak Bool) (v : V) (s : ρ) :
    drive g (Prod.fst <$> wrap (vault S f gate b) A (v, ())) s =
      (fun o => (o.1, o.2.2)) <$> serve (eager S be id f gate b) A (v, s) := by
  rw [drive_map, drive_wrap, serve_eq_drive]
  have := Sylvanite.Final.Cl.drive_map_state (M := M) (g := through (vault S f gate b) g)
    (g' := fun q s => hon (eager S be id f gate b q s)) (fun s => (s.1.1, s.2)) (fun q s => by
      rw [← drive_vault S g be e]; simp only [through, map_def, bind_assoc', pure_bind']) A ((v, ()), s)
  rw [this]
  simp only [map_def, bind_assoc', pure_bind']

theorem flat (M : Model Q R) : Flat S M := by
  intro lim b A
  constructor
  · have := Sylvanite.Final.Cl.drive_map_state (M := M) (g := fun q s => hon (leftBe S lim q s))
      (g' := through leftH fun q s => hon (S.clients lim q s)) (fun s => ((), s)) ?_
      (Prod.fst <$> wrap (vault S false ⊤ b) A ({}, ())) {}
    · rw [toVerif, serve_map, serve_wrap, this, drive_wrap_vault S _ (leftBe S lim) (fun _ _ => rfl), realParty]
      simp only [map_def, bind_assoc', pure_bind']
    · rintro (l | ⟨k, t, x⟩ | ⟨j, r⟩) s <;> simp [through, leftH, leftBe, map_def]
  · intro c
    have := drive_wrap_vault S (M := M) (through (leftRight c) fun q s => hon (S.clients ⊤ q s))
      (lrBe S c) ?_ true lim b A {} ([], {})
    · rw [withClients, serve_map, serve_wrap, toPriv, this, fnParty]
      simp only [map_def, bind_assoc', pure_bind']
    · rintro (l | ⟨k, t, x, k', x'⟩ | ⟨j, r⟩) s
      · simp [through, leftRight, loadRef, lrBe, map_def]
      · simp only [through, leftRight, lrBe]
        split
        · rfl
        · simp [map_def]
      · simp [through, leftRight, lrBe, map_def]

theorem adv_trans (p q r : PMF Bool) : adv p r ≤ adv p q + adv q r :=
  sup_le (tsub_le_tsub_add_tsub.trans (add_le_add le_sup_left le_sup_left))
    ((tsub_le_tsub_add_tsub (b := q true)).trans ((add_comm _ _).le.trans (add_le_add le_sup_right le_sup_right)))

theorem vault_bound (h : HopFn S M) : VaultBound S M := by
  intro lim A
  have real : ∀ b, S.withClients lim (toVerif S b A) = M.run (Prod.fst <$> serve (realParty S lim b) A ({}, {})) :=
    fun b => by
      rw [withClients, (flat S M lim b A).1]; simp only [map_def, bind_assoc', pure_bind']
  have fn : ∀ b, adv (M.run (Prod.fst <$> serve (realParty S lim b) A ({}, {})))
      (M.run (Prod.fst <$> serve (fnParty S false lim b) A ({}, [], {}))) ≤ S.verifAdv lim (toVerif S b A) :=
    fun b => (adv_le_of_close (h lim b A)).trans_eq (by
      rw [verifAdv, (flat S M lim b A).1]; simp only [map_def, bind_assoc', pure_bind'])
  have priv : ∀ b, adv (M.run (Prod.fst <$> serve (fnParty S false lim b) A ({}, [], {})))
      (M.run (Prod.fst <$> serve (fnParty S true lim b) A ({}, [], {}))) = S.privAdv (toPriv S lim b A) :=
    fun b => by rw [privAdv, (flat S M lim b A).2, (flat S M lim b A).2]
  rw [real, real]
  refine (adv_trans _ _ _).trans ((add_le_add (fn false) ((adv_trans _ _ _).trans (add_le_add (priv false).le
    ((adv_trans _ (M.run (Prod.fst <$> serve (fnParty S false lim true) A ({}, [], {}))) _).trans
      (add_le_add ?_ ((adv_comm ..).trans_le (fn true))))))).trans_eq
    (?_ : _ + (_ + (S.privAdv (toPriv S lim true A) + _)) = _))
  · rw [hop_sym S M lim A, adv_comm, priv]
  · ring

theorem vault_half (h : HopFn S M) (lim b) (A : VAdv M Leak Bool) :
    adv (S.withClients lim (toVerif S b A)) (M.run (Prod.fst <$> serve (fnParty S true lim b) A ({}, [], {}))) ≤
      S.verifAdv lim (toVerif S b A) + S.privAdv (toPriv S lim b A) := by
  rw [privAdv, (flat S M lim b A).2, (flat S M lim b A).2, verifAdv, withClients, (flat S M lim b A).1]
  refine (adv_trans _ _ _).trans (add_le_add ?_ le_rfl)
  simpa only [map_def, bind_assoc', pure_bind'] using adv_le_of_close (h lim b A)

/-! ### Queries -/

/-- Values of `fn` that a call needs. -/
def VQ.wShow : VQ → ℕ | .reveal _ => 1 | .pair .. => 2 | _ => 0
def VQ.wLoad : VQ → ℕ | .load .. => 1 | _ => 0
def VQ.wStart : VQ → ℕ | .start .. => 1 | _ => 0
def VQ.wFinish : VQ → ℕ | .finish .. => 1 | _ => 0

theorem cost_eager {Q' : Type} {R' : Q' → Type} {w : Q' → ℕ} {u : Cli Sides → ℕ} {c : ℕ} {v : VQ → ℕ}
    {be : ∀ q : Cli Sides, ρ → Comp Q' R' (q.Ans Leak × ρ)} {hn f} (hb : ∀ q s, (be q s).Cost w (u q))
    (hh : ∀ s r ν, (auth S hn f s r ν : Comp Q' R' _).Cost w c)
    (h1 : ∀ f d r l, u (.load l) ≤ v (.load f d r)) (h2 : ∀ k t xs x, u (.start k t x) ≤ v (.start k t xs))
    (h3 : ∀ j r, u (.finish j r) ≤ v (.finish j r)) (h4 : ∀ q, c * q.wShow ≤ v q) (gate b) (q : VQ) (s) :
    (eager S be hn f gate b q s).Cost w (v q) := by
  obtain ⟨s, t⟩ := s
  cases q with
  | load => exact ((hb ..).mono (h1 ..)).map _
  | alloc => exact (Cost.coin ..).map _
  | start =>
    simp only [eager, start]
    split
    · split
      · exact ((hb ..).mono (h2 ..)).map _
      · exact .pure ..
    · exact .pure ..
  | finish =>
    simp only [eager, finish]
    split
    · exact .pure ..
    · split
      · exact .pure ..
      · exact ((hb ..).mono (h3 ..)).map _
  | reveal i =>
    simp only [eager]
    split
    · exact ((hh ..).mono (by simpa [VQ.wShow] using h4 (.reveal i))).map _
    · exact .pure ..
  | pair i i' =>
    simp only [eager]
    split
    · split
      · exact (hh ..).bind' (fun _ => (hh ..).bind (m := 0) fun _ => .pure ..)
          (by have := h4 (.pair i i'); simp only [VQ.wShow] at this; omega)
      · exact .pure ..
    · exact .pure ..

theorem calls_auth (w f s r ν) :
    Calls (M := M) (RG := Cli.Ans Leak (I := Sides)) (auth S (fun c => alone (hon c)) f s r ν) w 0 := by
  unfold auth; split
  · exact (Calls.alone ..).map _
  · exact .pure ..

theorem calls_vault {w : Cli Sides → ℕ} {v : VQ → ℕ} (h1 : ∀ f d r l, w (.load l) ≤ v (.load f d r))
    (h2 : ∀ k t xs x, w (.start k t x) ≤ v (.start k t xs)) (h3 : ∀ j r, w (.finish j r) ≤ v (.finish j r))
    {A : VAdv M Leak Bool} {n} (h : Calls A v n) (f gate b s) :
    Calls (Prod.fst <$> wrap (vault S f gate b) A s) w n :=
  (Calls.wrap (fun q s => cost_eager S (u := w) (fun q _ => (Calls.call w q).map _) (calls_auth S w f) h1 h2 h3
    (by simp) gate b q s) h s).map _

variable {A : VAdv M Leak Bool} {n m c : ℕ} (lim : ℕ∞) (b : Bool)

theorem hashes_auth (hf : ∀ pk r t x, (S.fn pk r t x).QBound c) (s r ν) :
    Hashes (M := M) (RG := Cli.Ans Leak (I := Sides)) (auth S (fun c => alone (hon c)) true s r ν) c :=
  Hashes.map (Hashes.hon (c := ideal S s.valid r ν) (by unfold ideal; split; exacts [hf .., .pure ..])) _

theorem toPriv_hashes (hf : ∀ pk r t x, (S.fn pk r t x).QBound c) (h : Hashes A n) (h' : Calls A VQ.wShow m) :
    Hashes (toPriv S lim b A) (n + c * m) :=
  (Hashes.wrap (fun q s => cost_eager S (u := fun _ => 0) (c := c) (fun q _ => (Hashes.call q).map _)
    (hashes_auth S hf)
    (by simp) (by simp) (by simp) (fun _ => le_rfl) lim b q s) h (h'.smul c) _).map _

theorem toPriv_loads (h : Calls A VQ.wLoad n) : Calls (toPriv S lim b A) Cli.wLoad n :=
  calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..
theorem toPriv_starts (h : Calls A VQ.wStart n) : Calls (toPriv S lim b A) Cli.wStart n :=
  calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..
theorem toPriv_finishes (h : Calls A VQ.wFinish n) : Calls (toPriv S lim b A) Cli.wFinish n :=
  calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..

theorem toVerif_hashes (h : Hashes A n) : Hashes (toVerif S b A) n := by
  have := Hashes.wrap (k := vault S false ⊤ b) (fun q s => cost_eager S (u := fun _ => 0) (c := 0) (v := fun _ => 0)
    (fun q _ => (Hashes.call q).map _) (fun s r ν => .pure ..) (by simp) (by simp) (by simp) (by simp) ⊤ b q s)
    h (Calls.zero A) ({}, ())
  exact (Hashes.wrap (w := fun _ => 0) (by rintro (_ | _ | _) _ <;> exact (Hashes.call _).map _) (this.map _)
    (Calls.zero _) ()).map _

theorem calls_left {w : Cli (List Bytes) → ℕ} {B : M.Adv (Cli Sides) (Cli.Ans Leak) Bool}
    (h : Calls B (fun q => w (left q)) n) : Calls (Prod.fst <$> wrap leftH B ()) w n :=
  (Calls.wrap (by rintro (_ | _ | _) _ <;> exact (Calls.call ..).map _) h ()).map _

theorem toVerif_loads (h : Calls A VQ.wLoad n) : Calls (toVerif S b A) Cli.wLoad n :=
  calls_left (calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..)
theorem toVerif_starts (h : Calls A VQ.wStart n) : Calls (toVerif S b A) Cli.wStart n :=
  calls_left (calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..)
theorem toVerif_finishes (h : Calls A VQ.wFinish n) : Calls (toVerif S b A) Cli.wFinish n :=
  calls_left (calls_vault S (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h ..)

end Sylvanite.Tok.Vault
