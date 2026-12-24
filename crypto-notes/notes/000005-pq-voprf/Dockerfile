# In the root of the repository: docker build -t sylvanite -f notes/000005-pq-voprf/Dockerfile . && docker run --rm sylvanite
# Builds every tool from the pins of tools/pins.toml, then runs check.sh full, on x86-64 with AVX-512. Allow on the order of 100 GB of memory and of disk, and about a day and a half.
FROM debian:trixie-20261027-slim@sha256:f6b08b09a05725f9431502d3b5714f5c4576e82c1a84fa1debe0c24a7e0c3ec4
RUN apt-get update && apt-get install -y --no-install-recommends \
  bash bubblewrap build-essential bzip2 ca-certificates curl git jq nix-bin nodejs perl pkg-config procps rsync rustup time unzip xz-utils zstd \
  python3 python3-mpmath python3-numpy python3-scipy python3-sympy && rm -rf /var/lib/apt/lists
# Without a sandbox, Nix stops if a build has left its home directory behind.
RUN mkdir -p /etc/nix && printf 'build-users-group =\nsandbox = false\npost-build-hook = /etc/nix/clean\n' > /etc/nix/nix.conf && \
  printf '#!/bin/sh\nrm -rf /homeless-shelter\n' > /etc/nix/clean && chmod +x /etc/nix/clean
ENV PATH=/root/.cache/sylvanite/bin:/root/.cargo/bin:$PATH
COPY tools /crypto-notes/tools
COPY notes /crypto-notes/notes
WORKDIR /crypto-notes/notes/000005-pq-voprf
RUN tools/setup.sh && cargo install --locked cargo-fuzz@0.13.2 cargo-mutants@27.1.0 && \
  rustup toolchain install nightly-2026-11-14 --profile minimal -c miri -c rust-src
CMD ["./check.sh", "full"]
