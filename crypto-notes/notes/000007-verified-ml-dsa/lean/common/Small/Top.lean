import Small.TopMain
import Small.TopReal
import Small.Clean
/-! An image that passes the checks carries out its program. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir
attribute [local irreducible] fuel

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source} {ε : Type} {code : ε → Proc}
/-- Parts L and W, the checks, and the entries. -/
structure Built (D : Data) (vec) (S : Source) (code : ε → Proc) : Prop where
  lowers : Lowers (D.cfg vec)
  walks : Walks
  source : S.Ok
  data : D.Ok vec S
  entry : ∀ e, (key (code e).head.name, code e) ∈ S.E

theorem ending_clean (h : D.Ok vec S) {p : Proc} {c : Call} (hc : Of D p c) {l : List (List Nat)} {x : List Nat}
    (e : l ++ [x] = D.ending p.head c.P) : x = c.clean := by
  unfold Data.ending at e
  split at e
  · rename_i g a L hg
    have w : c.work = g.w + g.w' := by have := hc.entry; rw [hg] at this; exact (Prod.mk.inj this).2
    have k : ∀ r < 64, (r ∈ D.T.free ∧ r ∉ saved D.T ↔ r ∈ D.T.free ∧ r ≠ 30) := by rcases h.two with t | t <;> rw [t] <;> decide
    rw [List.cons.inj (List.append_inj' e rfl).2 |>.1, Call.clean, w, hc.T, hc.I, List.append_assoc _ (List.replicate D.stack 0), List.replicate_append_replicate]
    congr 3
    refine List.map_congr_left fun r hr => ?_
    simp only [k r (List.mem_range.1 hr), Call.top, Call.over, over, hc.T]
    split
    · rename_i z; rw [z]
    · rfl
  · cases l <;> cases e
theorem last_replace (G) (x : List Nat) : ∀ t : Events, (replace G (t ++ [.leak x])).getLast? = some (.leak x)
  | [] => rfl
  | [e] => by rw [List.cons_append, List.nil_append, replace_cons G e [.leak x] nofun]; rfl
  | a :: b :: t => by
    by_cases h : (∃ l, a = .leak l) ∧ ∃ d p o, b = .hash d p o
    · obtain ⟨⟨l, rfl⟩, d, p, o, rfl⟩ := h
      rw [List.cons_append, List.cons_append, replace, List.getLast?_append, last_replace G x t]; rfl
    · rw [List.cons_append, replace, List.getLast?_cons, last_replace G x (b :: t)]
      · rfl
      · intro l d p o t' e e'
        exact h ⟨⟨l, e⟩, d, p, o, (List.cons.inj e').1⟩
theorem Built.ideal (B : Built D vec S code) (e P ins junk s O)
    (hR : ((D.binary code).call code e P ins junk true).Ready s ins) (hn : Ev.fault ∉ trace O (code e) ins) :
    let c := (D.binary code).call code e P ins junk true
    c.events O s = ((D.tr vec S (code e) P).feed (trace O (code e) ins)).1 ∧ noLeak (c.events O s) = marks O (code e) ins ∧
      ∃ u, c.events O s = u ++ [.leak c.clean] := by
  intro c
  have hc : Of D (code e) c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n, u, m, x, h0, h1, h2, h3, ⟨l, h4⟩, h5, h6⟩ :=
    entire (c := c) B.lowers B.walks B.source B.data (B.entry e) hc hR O hn (covers_sure hR) (calls_of (c := c) hR fun _ _ _ h => h)
      fun f a d k i hk hi vs fp s r hr => by
        obtain ⟨rfl, k1, k2, k3⟩ := hook_at B.data hk hi
        exact hook_runs hR B.data.two rfl k1 k2 k3 _ vs fp s r hr
  obtain ⟨k, hk⟩ : ∃ k, fuel = n + (k + 1) := ⟨fuel - n - 1, by omega⟩
  have all : c.events O s = u ++ [.leak x] := by
    show c.runs O fuel s = _
    rw [hk, runs_steps h1, runs_succ, if_pos h2, h3]
  exact ⟨all.trans h5.symm, by rw [all, noLeak_append, h6]; exact List.append_nil _, u, by rw [all, ← ending_clean B.data hc h4]⟩

/-- **With the hash functions as oracles.** -/
theorem Built.implements (B : Built D vec S code) :
    Implements (D.binary code) code fun e P => D.tr vec S (code e) P := fun e P ins junk s O hR hn =>
  have := B.ideal e P ins junk s O hR hn
  ⟨this.2.1, this.1⟩
/-- Real for a given G. -/
def RealBy (B : Binary ε) (code : ε → Proc) (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk
    (c true).Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → (c false).events O s = replace G ((c true).events keccakOracle s)
/-- **With the code of the hash functions.** -/
theorem Built.realBy (B : Built D vec S code) : RealBy (D.binary code) code (D.sponge S) := by
  refine fun e P ins junk s O hR hn => ?_
  let c := (D.binary code).call code e P ins junk true
  let c' := (D.binary code).call code e P ins junk false
  have hc : Of D (code e) c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hR' : c'.Ready s ins := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  obtain ⟨n, u, m, x, h0, h1, h2, h3, -, h5, -⟩ :=
    entire (N := lumped c' O (D.sponge S)) B.lowers B.walks B.source B.data (B.entry e) hc hR keccakOracle hn
      (fun s pc l s' a b _ d => .inl (covers_sure hR' s pc l s' a b nofun d))
      (calls_of (c := c') (O := O) (N := lumped c' O (D.sponge S)) hR' fun _ _ _ h => .inl h)
      fun f a d k i hk hi vs fp s r hr => sponge_runs B.walks B.source B.data hR rfl rfl O hk hi _ vs fp s r hr
  obtain ⟨j, hj⟩ : ∃ k, fuel = n + (k + 1) := ⟨fuel - n - 1, by omega⟩
  rw [(B.ideal e P ins junk s keccakOracle hR hn).1]
  refine Eq.trans ?_ (congrArg _ h5.symm)
  show c'.runs O fuel s = _
  obtain ⟨-, v, b, d⟩ := runs_lumped rfl h1 (j + 1) [.leak x] nofun
  rw [hj, b, d, runs_succ, if_pos (show m.ip = c'.P.back from h2)]
  exact congrArg _ h3
theorem Built.real (B : Built D vec S code) : Real (D.binary code) code := ⟨_, B.realBy⟩
/-- **What a call leaves behind.** -/
theorem Built.wipes (B : Built D vec S code) : Wipes (D.binary code) code := fun e P ins junk s O hR hn => by
  have hR' : ((D.binary code).call code e P ins junk true).Ready s ins :=
    ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  obtain ⟨G, k⟩ := B.real
  obtain ⟨u, k'⟩ := (B.ideal e P ins junk s keccakOracle hR' hn).2.2
  rw [k e P ins junk s O hR' hn, k']
  exact last_replace ..

end Small
