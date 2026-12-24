//! Plays against the inner proof and the fold of two layers. Registered lists hold 24 honest keys in the class of 256
//! slots. An inner proof goes to CheckInner and, inside an aggregate, to Verify, under a system that is built from the
//! circuits of the run. On the module digest the reference verifier must give the same answers. A refusal names the
//! first test of the inner verifier that fails, or the rows that the adversary's run of the circuit finds false.
#![allow(clippy::duplicate_mod, dead_code)]

#[path = "inner/trapdoor.rs"]
mod trapdoor;
#[path = "inner"]
mod module {
    use aggregate_verify::prover::pins_module as pins;
    use aggregate_verify::two_layer as form;
    use prove as eng;
    const NAME: &str = "module";
    const MODULE: bool = true;
    #[path = "form.rs"]
    mod plays;
    mod spy;
    mod world;
}
#[path = "inner"]
mod ring {
    use aggregate_verify::prover::pins_ring as pins;
    use aggregate_verify::ring as form;
    use prove_ring as eng;
    const NAME: &str = "ring";
    const MODULE: bool = false;
    mod any;
    #[path = "form.rs"]
    mod plays;
    mod spy;
    mod world;
}
